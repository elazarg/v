#!/usr/bin/env -S python3 -B
"""Independent value and work checks for word control flow and public bounds."""

from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

from loan import fixture, reject
from selection_baseline import fields, trace_event
from shortlist import ROOT, invoke, require


EXAMPLE = ROOT / 'examples/word-core'


def score_cost(x):
    # Each live digit pays a comparison and branch, two assignments and next.
    # Exhausting the limit skips the break visit.
    digits = len(str(x)) if x else 0
    full = 1 + 6 + 4 + 1
    final = 1 + 1 if digits < 10 else 0
    return 4 + 2 + full * digits + final + 4


def digits(cli, path):
    lib = (EXAMPLE / 'score.vlib').read_text()
    for x in (0, 1, 10, 41, 99, 100000000, 1000000000, 2**32 - 1):
        fixture(path, lib, f'word answer = score({x}); drop answer;')
        event, ledger = trace_event(invoke(cli, 'trace', path).splitlines(), 'word answer ')
        require(fields(event)['value'] == min(15, sum(map(int, str(x)))), event)
        require(fields(ledger)['work'] == score_cost(x) + 2, ledger)

    trace = invoke(cli, 'trace', EXAMPLE / 'client.v')
    require('drop combined value=20 ' in trace, trace)
    event, _ = trace_event(trace.splitlines(), 'call scoreAll(')
    work = 3 + sum(7 + score_cost(x) for x in (0, 41, 2**32 - 1))
    require('words=[0, 5, 15]' in event and f'spent={work} ' in event, event)
    # The worst case is attained on ten-digit inputs.
    worst = score_cost(2**32 - 1)
    fixture(path, lib.replace('steps infer', f'steps at_most {worst - 1}', 1))
    reject(cli, path, f'cannot prove {worst} ≤ {worst - 1}')


def choices(cli, path):
    source = (EXAMPLE / 'score.vlib').read_text() + """
    fn eager(word x) returns word steps infer ensures result <= 15 {
      return select(x, score(x), score(0));
    }
    fn lazy(word x) returns word steps infer ensures result <= 15 {
      if x { return score(x); } else { return score(0); }
    }
    """
    for x in (0, 41, 2**32 - 1):
        fixture(path, source, f'word a = eager({x}); word b = lazy({x}); drop a; drop b;', steps=1000)
        trace = invoke(cli, 'trace', path).splitlines()
        a, eager = trace_event(trace, 'word a ')
        b, lazy = trace_event(trace, 'word b ')
        require(fields(a)['value'] == fields(b)['value'], trace)
        # Both evaluate a test, transfer, one argument and return.
        # Eager selection also evaluates the second argument and call.
        require(fields(eager)['work'] - fields(lazy)['work'] == 1 + score_cost(0), trace)
    # Reject before evaluating the argument or executing a large loop.
    fixture(path, """
    fn slow(word x) returns word steps infer {
      let a = x;
      repeat 1000000000 { set a = a + 1; }
      return a;
    }
    """, "word a = slow(absent); drop a;", steps=1)
    reject(cli, path, 'only 1 guaranteed')


def differential(cli, path):
    """Mix break, next and fallthrough with wrapping updates in 960 calls."""
    rng = random.Random(566)
    radix = 2**32
    for _ in range(24):
        mul = rng.choice([0, 1, 3, 127, radix - 1])
        limit = rng.randrange(10)
        cutoff = rng.randrange(5)
        cap = rng.randrange(1, 1000)
        function = f"""
        fn evolve(word x) returns word steps infer ensures result <= {cap} {{
          let a = x;
          repeat {limit} {{
            if a % 5 == {cutoff} {{ break; }}
            set a = a * {mul} + 1;
            if a % 2 {{ next; }}
            set a = a - 3;
          }}
          return min(a, {cap});
        }}
        """
        inputs = [0, 1, 2, radix - 1] + [rng.randrange(radix) for _ in range(36)]
        calls = '\n'.join(f'word y = evolve({x}); drop y;' for x in inputs)
        fixture(path, function, calls, steps=100000)
        trace = invoke(cli, 'trace', path)
        events = [line.split(' | ') for line in trace.splitlines() if line.startswith('word y ')]
        require(len(events) == len(inputs), trace)
        for x, (event, ledger) in zip(inputs, events):
            a = x
            # Argument, local, loop setup, clamped return and pool binding.
            ticks = 1 + 2 + 2 + 4 + 1
            for _ in range(limit):
                ticks += 6  # Remainder, comparison and branch.
                if a % 5 == cutoff:
                    ticks += 1
                    break
                a = (a * mul + 1) % radix
                ticks += 6 + 4 + 1  # Update, parity test and visit decision.
                if a % 2 == 0:
                    a = (a - 3) % radix
                    ticks += 4
            actual = fields(event)['value'], fields(ledger)['work']
            expected = min(a, cap), ticks
            require(actual == expected, f'{function}\ninput {x}: expected {expected}, got {actual}')


def immediate_conditions(cli, path):
    # Same register-immediate transfer regardless of arm layout, comparison
    # direction or fallthrough. Check exact receipts on both paths.
    for test in ('t == 0', '0 == t', 't < 1', '1 > t', 't <= 0', '0 >= t'):
        for second in ('return t - 1;', 'else { return t - 1; }'):
            code = f'''fn remaining(word t) returns word steps infer {{
              if {test} {{ return 0; }} {second}
            }}'''
            for t in (0, 1, 4294967295):
                fixture(path, code, f'word y = remaining({t}); drop y;')
                event, state = trace_event(invoke(cli, 'trace', path).splitlines(), 'word y ')
                require(fields(event)['value'] == max(0, t-1), event)
                # One argument and one pool binding, then test and chosen return.
                require(fields(state)['work'] == 2 + 1 + (2 if t == 0 else 4), state)
            fixture(path, code.replace('steps infer', 'steps at_most 4'))
            reject(cli, path, 'cannot prove 5')
    # An expression in the predicate still pays for the entire computation.
    fixture(path, '''fn f(word x) returns word steps at_most 5 {
      if x + 1 == 0 { return 0; } else { return x - 1; }
    }''')
    reject(cli, path, 'cannot prove 10')


def control(cli, path):
    source = """
    fn nested(word x) returns word steps infer {
      state s { count = x; }
      repeat 0 { set s.count = 0; }
      repeat 3 {
        repeat 5 { set s.count = s.count + 1; break; }
        if s.count == 2 { next; }
        set s.count = s.count + 2;
      }
      if x { set s.count = s.count + 1; }
      return s.count;
    }
    """
    for x in (0, 1, 2**32 - 1):
        fixture(path, source, f'word answer = nested({x}); drop answer;')
        trace = invoke(cli, 'trace', path)
        y = x
        for _ in range(3):
            y = (y + 1) % 2**32
            if y != 2:
                y = (y + 2) % 2**32
        y = (y + bool(x)) % 2**32
        require(f'drop answer value={y} ' in trace, trace)
    for stmt, diagnostic in [
        ('repeat 1 { if x { next; } else { break; } next; }', 'unreachable statement'),
        ('set x = 0;', 'read-only word parameter'),
        ('repeat 0 { set absent = 0; }', "unknown word 'absent'"),
        ('repeat len(buf) { break; }', 'literal visit limit'),
        ('repeat 1 { load buf[i] into x; }', 'array operations'),
    ]:
        fixture(path, f'fn bad(word x) returns word steps infer {{ {stmt} return x; }}')
        reject(cli, path, diagnostic)


def contracts(cli, folder):
    spec = folder / 'reference.vlib'
    candidate = folder / 'candidate.vlib'
    source = "fn flag(word x) returns word steps infer ensures result <= 1 { return x != 0; }"
    spec.write_text(source)
    # A zero constant satisfies the cap even though it is the wrong predicate.
    for cap in (0, 1, 2, None):
        clause = '' if cap is None else f' ensures result <= {cap}'
        candidate.write_text(source.replace(' ensures result <= 1', clause).replace('x != 0', '0'))
        allowed = cap in (0, 1)
        result = invoke(cli, 'check', candidate, '--against', spec, 'flag', accept=allowed)
        require('result <= 1' in result, result)
    for expr in ('x', 'x - 1', 'select(x, 0, 2)', 'min(x, 3)'):
        candidate.write_text(source.replace('x != 0', expr))
        error = invoke(cli, 'check', candidate, accept=False)
        require('cannot prove result <= 1' in error, error)
    candidate.write_text(source.replace('<= 1', '<= 4294967296'))
    require('exceeds 4294967295' in invoke(cli, 'check', candidate, accept=False), 'bad cap')
    # Only the published bound may justify the caller's reservation.
    client = folder / 'owner.vlib'
    client.write_text("""
    use "reference.vlib";
    own fn maybe(array, word x) returns array
    prove { grant <= capacity + 14, frames <= 1; } {
      word n = flag(x);
      reserve n; match { ready { fill x; } refused {} }
    }
    """)
    invoke(cli, 'check', client)
    spec.write_text(source.replace(' ensures result <= 1', ''))
    error = invoke(cli, 'check', client, accept=False)
    require('grant: cannot prove' in error, error)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        cli = Path(sys.argv[1])
        digits(cli, folder / 'digits.v')
        choices(cli, folder / 'choices.v')
        differential(cli, folder / 'differential.v')
        immediate_conditions(cli, folder / 'immediate.v')
        control(cli, folder / 'control.v')
        contracts(cli, folder)
    print('Word loop semantics, result bounds, substitution and reservation passed.')
