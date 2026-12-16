#!/usr/bin/env -S python3 -B
"""Check exact word guarantees across provider, import and control-flow boundaries."""

from pathlib import Path
import os
import random
import secrets
import sys
from tempfile import TemporaryDirectory

from loan import fixture
from selection_baseline import fields, trace_event
from shortlist import ROOT, invoke, require

EXAMPLE = ROOT / 'examples/exact-words'
RADIX = 2**32


def providers(cli, tmp):
    ref = EXAMPLE / 'reference.vlib'
    compact = EXAMPLE / 'compact.vlib'
    names = ('remaining', 'active', 'advance')
    report = invoke(cli, 'check', compact, '--against', ref, *names)
    for name in names:
        require(any(f'verified {name} ' in line and 'result ==' in line
                    for line in report.splitlines()), report)

    # The same caller is verified against each imported interface. Relabel
    # and permute the actual arguments to catch positional substitution bugs.
    provider = tmp / 'provider.vlib'
    caller = tmp / 'caller.vlib'
    caller.write_text('''use "provider.vlib";
    fn jump(word d, word x) returns word steps infer
        ensures result == x + 6 * d {
      return advance(advance(x, d), d);
    }
    fn status(word x) returns word steps infer
        ensures result == (select(x, x - 1, 0) != 0) ensures result <= 1 {
      return active(remaining(x));
    }
    ''')
    for source in (ref, compact):
        provider.write_text(source.read_text())
        invoke(cli, 'check', caller)
        client = tmp / 'run.v'
        for x, d in [(0, 1), (1, RADIX - 1), (2, 0), (RADIX - 1, RADIX - 2)]:
            fixture(client, 'use "caller.vlib";', f'''
            word a = jump({d}, {x}); word b = status({x});
            drop a; drop b;''')
            trace = invoke(cli, 'trace', client)
            for slot, val in [('a', (x + 6*d) % RADIX), ('b', int(x > 1))]:
                require(f'drop {slot} value={val} ' in trace, trace)

    def incompatible(name, old, new, diagnostic):
        source = compact.read_text()
        require(old in source, old)
        provider.write_text(source.replace(old, new))
        invoke(cli, 'check', provider)
        error = invoke(cli, 'check', provider, '--against', ref, name, accept=False)
        require(diagnostic in error, error)

    incompatible('active', 'ticks != 0', '0', 'must preserve result ==')
    incompatible('active', 'ensures result <= 1', '', 'must publish result <= 1')
    incompatible('remaining', 'select(ticks, ticks - 1, 0) {\n  if ticks == 0 { return 0; }',
                 'ticks - 1 {', 'must preserve result ==')
    incompatible('advance', 'ensures result == 3 * d + x', '', 'must preserve result ==')
    error = invoke(cli, 'check', caller, accept=False)
    require('no exact result contract' in error, error)
    error = invoke(cli, 'check', ref, '--against', compact, 'advance', accept=False)
    require('steps' in error, error)


def maps(cli, tmp):
    template = (EXAMPLE / 'countdown.v').read_text().replace('compact.vlib', 'provider.vlib')
    start = template.index('  push')
    end = template.index('  call')
    path = tmp / 'scan.v'
    for name, price in [('reference', 7), ('compact', 5)]:
        (tmp / 'provider.vlib').write_text((EXAMPLE / f'{name}.vlib').read_text())
        for words in ([], [0], [RADIX - 1], [0, 1, RADIX - 1], [3, 2, 1, 0]):
            pushes = ''.join(f'  push data {w};\n' for w in words)
            path.write_text(template[:start] + pushes + template[end:])
            event, ledger = trace_event(invoke(cli, 'trace', path).splitlines(), 'call transformAll(')
            expected = [max(0, w - 1) for w in words]
            require(f'words={expected}' in event, event)
            # Setup, final test, then load, argument, store and loop control.
            fixed = 3 + len(words) * (2 + 1 + 2 + 2)
            reserved = fixed + price * len(words)
            spent = fixed + sum(3 if name == 'compact' and w == 0 else price for w in words)
            require(fields(event)['reserved'] == reserved, event)
            require(fields(event)['spent'] == spent, event)
            require(fields(ledger)['work'] == spent + 1, ledger)


def control(cli, tmp):
    path = tmp / 'control.vlib'

    def check(post, body, diagnostic=None):
        path.write_text(f'fn f(word x) returns word steps infer ensures result == {post} {{ {body} }}')
        result = invoke(cli, 'check', path, accept=diagnostic is None)
        if diagnostic:
            require(diagnostic in result, result)

    check('select(x, x - 1, 0)', 'return x - 1;', 'x=0) expected 0, got 4294967295')
    check('x + 1', 'return select(x == 4294967295, x, x + 1);',
          'x=4294967295) expected 0, got 4294967295')
    check('y', 'let y = x; return y;', "unknown word 'y'")
    check('f(x)', 'return x;', 'cannot call')
    check('x ensures result == x', 'return x;', 'duplicate exact result')
    check('x', 'let a = x; repeat 0 { set a = 0; } return a;')
    check('x', 'let a = x; repeat 512 { next; } return a;')
    check('x', 'let a = x; repeat 1000000000 { next; } return a;', 'symbolic work limit')
    check('x', 'let a = x; repeat 25 { set a = a + a; } return a;', 'x=1) expected 1, got 33554432')
    check('0', 'let a = x; repeat 30 { set a = a * a; } return a;', 'symbolic work limit')
    check('select(x, 3*x, x-1)', '''
      let a = x;
      if x { set a = a + a + a; } else { set a = a + 4294967295; }
      return a;''')
    # Inner break commits its preceding write and resumes the outer body.
    body = '''let a = x;
      repeat 3 {
        repeat 4 { set a = a + 2; break; }
        set a = a - 1;
        next;
      }
      return a;'''
    check('x + 3', body)
    check('x + 3', body.replace('break;', 'next;'), 'expected 3, got 21')
    check('select(x, x + 2, x + 5)', '''
      let a = x;
      repeat 1 {
        set a = a + 2;
        if x { break; }
        set a = a + 3;
      }
      return a;''')
    # A fall-through join needs no second copy of the frame for the suffix.
    frame = ''.join(f'let r{i} = x; ' for i in range(64))
    branch = 'if x { set r0 = x; } '
    check('x', frame + branch*800 + 'return r0;')
    check('x', frame + branch*1000 + 'return r0;', 'symbolic work limit')
    check('x * (x + 1)', 'return x*x + x;')
    # Every pair of successive integers includes an even one. Equality
    # as functions on this finite ring can go beyond coefficient equality.
    check('0', 'return 2147483648*x*(x-1);', 'derived')
    check('0', 'return 65536*x*65536*x;')
    check('select(x, x - 1, 0)', 'if x < 1 { return 0; } else { return x - 1; }')


def literal_claims(cli, tmp):
    # Inlining a local into its postcondition preserves the result even
    # across operators that treat a polynomial as an opaque factor.
    path = tmp / 'literal.vlib'
    funcs = []
    for seed in range(500):
        rng = random.Random(seed)
        x, y = rng.sample(['x', 'y', '0', '1', '4294967295'], 2)
        local = rng.choice([f'{x} + {y} - {y}', f'{x} * {y} - {y} * {x}',
                            f'2 * {x} - {x}', f'{x} + {x} + {x}', f'{x} * {y} + {x}'])
        value = 'slot'
        for _ in range(rng.randint(1, 4)):
            a, b = value, rng.choice(['x', 'y', '0', '1', '4294967295', 'slot'])
            if rng.randrange(2):
                a, b = b, a
            op = rng.choice(['+', '-', '*', '/', '%', 'min', 'select', '==', '!=', '<', '<=', '>', '>='])
            if op == 'min':
                value = f'min({a}, {b})'
            elif op == 'select':
                value = f'select({a}, {b}, x)'
            else:
                value = f'({a} {op} {b})'
        post = value.replace('slot', f'({local})')
        funcs.append(f'fn literal{seed}(word x, word y) returns word steps infer '
                     f'ensures result == {post} {{ let slot = {local}; return {value}; }}')
    for i in range(0, len(funcs), 50):
        path.write_text('\n'.join(funcs[i:i+50]))
        invoke(cli, 'check', path)

    def check(post, body, ok=True):
        path.write_text(f'fn f(word x, word y) returns word steps infer '
                        f'ensures result == {post} {{ {body} }}')
        result = invoke(cli, 'check', path, accept=ok)
        if not ok:
            require('cannot prove result' in result, result)

    check('(x + y - y) / y', 'let c = x + y - y; return c / y;')
    check('(x + y - y) % y', 'let c = x + y - y; return c / y;', False)
    body = 'let r = 1; if y {} else { set r = 2; } return (x + r) * 3;'
    check('select(y, x + 1, x + 2) * 3', body)
    check('select(y, x + 1, x + 3) * 3', body, False)
    for expr in ['x % 4 < 4', '4 > x % 4', 'min(x, 3) < 4', 'x / 2 < 2147483648',
                 'select(y, x % 4, 2) <= 4', 'x % 4 <= 3', '3 >= x % 4']:
        check('1', f'return {expr};')
    check('0', 'return x % 4 > 3;')
    for expr in ['x % 0 < 4', 'x % y < y', 'x % 4 < 3', 'x % 4 <= 2', 'x % 4 == 3', 'x + 1 > x']:
        check('1', f'return {expr};', False)


def polynomial(cli, tmp):
    # Compare across actual provider boundaries. Other checks below exercise
    # body vs formula, including identities with zero divisors in the ring.
    left = tmp / 'left.vlib'
    right = tmp / 'right.vlib'
    pairs = [('a*b', 'b*a'), ('min(a,b)', 'min(b,a)'), ('a/1', 'a'),
             ('a*(b+1)', 'b*a+a'), ('a*b-b*a', '0'), ('min(a,a)', 'a'),
             ('(a*b)*4294967295', '0-b*a'), ('a/0', 'a/0')]
    for first, second in pairs:
        for path, post in ((left, first), (right, second)):
            path.write_text(f'fn f(word a, word b) returns word steps infer '
                            f'ensures result == {post} {{ return {second}; }}')
        invoke(cli, 'check', right, '--against', left, 'f')
    for first, second in [('a-b', 'b-a'), ('a/b', 'b/a'), ('a%b', 'b%a'),
                          ('(a/b)*b', 'a'), ('a*a', 'a'), ('a*b', 'a+b'),
                          ('min(a,b)+1', 'min(a+1,b+1)')]:
        right.write_text(f'fn f(word a, word b) returns word steps infer '
                         f'ensures result == {first} {{ return {second}; }}')
        require('cannot prove result' in invoke(cli, 'check', right, accept=False), first)

    seed = int(os.environ.get('V_TEST_SEED', secrets.randbits(63)))
    print(f'Polynomial differential tests using V_TEST_SEED={seed}', flush=True)
    rng = random.Random(seed)
    funcs, cases = [], []
    for i in range(48):
        # Multiply two independent linear forms in Python. The V checker
        # receives a shuffled, expanded polynomial and a factored body.
        names = ['a', 'b', 'c', '1']
        rows = [[rng.randrange(RADIX) for _ in names] for _ in range(2)]
        terms = [f'{(u*v) % RADIX}*{y}*{x}'
                 for u, x in zip(rows[0], names) for v, y in zip(rows[1], names)]
        rng.shuffle(terms)
        forms = [' + '.join(f'{x}*{c}' for c, x in zip(row, names)) for row in rows]
        funcs.append(f'fn poly{i}(word a, word b, word c) returns word steps infer '
                     f'ensures result == {" + ".join(terms)} {{ return ({forms[0]}) * ({forms[1]}); }}')
        args = [rng.randrange(RADIX) for _ in range(3)]
        u, v = [sum(x*c for x, c in zip(args + [1], row)) for row in rows]
        cases.append((f'poly{i}({", ".join(map(str, args))})', (u*v) % RADIX))
    calls = '\n'.join(f'word result = {call}; drop result;' for call, _ in cases)
    path = tmp / 'poly.v'
    fixture(path, '\n'.join(funcs), calls, steps=10000)
    trace = invoke(cli, 'trace', path)
    values = [fields(line)['value'] for line in trace.splitlines() if line.startswith('word result ')]
    require(values == [v for _, v in cases], (seed, values, cases))
    # Change one mixed coefficient. Diagonal samples alone cannot see it.
    right.write_text(funcs[-1].replace(' { return', ' + a*b - a*c { return'))
    require('cannot prove result' in invoke(cli, 'check', right, accept=False), seed)


def affine(cli, tmp):
    rng = random.Random(173)
    source = []
    for i in range(40):
        a, b, c = (rng.randrange(RADIX) for _ in range(3))
        n = rng.randrange(1, 9)
        # Compute the invariant independently in Python's unbounded integers.
        u, v, w = 1, 0, 0
        for _ in range(n):
            u, v, w = (a*u) % RADIX, (a*v-b) % RADIX, (a*w+c) % RADIX
        source.append(f'''fn iterate{i}(word x, word y) returns word steps infer
          ensures result == {u}*x + {v}*y + {w} {{
          let r = x;
          repeat {n} {{ set r = {a}*r - y*{b} + {c}; }}
          return r;
        }}''')
    path = tmp / 'affine.vlib'
    path.write_text('\n'.join(source))
    invoke(cli, 'check', path)
    # Equal at zero and every diagonal input, different on the basis.
    path.write_text(source[-1].replace(f'+ {w} {{', f'+ {w} + x - y {{'))
    error = invoke(cli, 'check', path, accept=False)
    require('x=1, y=0' in error, error)


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        for suite in (providers, maps, control, literal_claims, affine, polynomial):
            suite(sys.argv[1], Path(directory))
