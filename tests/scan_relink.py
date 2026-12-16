#!/usr/bin/env -S python3 -B
"""Relink the reference scan and exercise the same source under both providers."""

from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

from loan import fixture
from selection_baseline import fields, trace_event
from shortlist import ROOT, invoke, require


EXAMPLE = ROOT / 'examples/exact-words'
RADIX = 2**32


def calculate(words, cursor, compact):
    # Literal and bind, two loop setups and failed tests, read and return.
    fixed = 2 + 2 * 3 + 2
    # Pair reversal. Address i costs one, len(data)-1-i costs five.
    reversal = 1 + 5 + 4 + 2
    # Load, read both arguments, call countdown and advance, assign.
    edit = 2 + 2 + (5 + 6 if compact else 7 + 21) + 1
    # Store, with eager select and its test, plus loop control.
    store = 1 + (1 + 4 + 1 + 1 + 1) + 1
    rate = edit + store + 2
    reserved = fixed + (reversal // 2 + rate) * len(words)
    spent = fixed + reversal * (len(words) // 2)
    result = []
    for x in reversed(words):
        cursor = (cursor + 3 * max(0, x - 1)) % RADIX
        result.append(cursor if x else 0)
        spent += rate - (2 if compact and not x else 0)
    return cursor, result, reserved, spent


def compare(cli):
    client = EXAMPLE / 'scan.vlib'
    fast = EXAMPLE / 'compact.vlib'
    output = invoke(cli, 'check', fast, '--against', client, '--scan', 'accumulate')
    require('verified accumulate' in output and '2 leading scans' in output, output)
    for compact in (False, True):
        _, _, zero, _ = calculate([], 0, compact)
        _, _, one, _ = calculate([0], 0, compact)
        require(f'{one-zero}*n + {zero}' in output, output)


def differential(cli, tmp):
    client = EXAMPLE / 'scan.vlib'
    fast = EXAMPLE / 'compact.vlib'
    rng = random.Random(812)
    cases = [([], RADIX - 1), ([0], 2), ([1, 0], 3), ([4, 0, 1, RADIX - 1, 3], 8)]
    cases += [([rng.choice([0, 1, RADIX - 1, rng.randrange(RADIX)]) for _ in range(n)],
               rng.randrange(RADIX)) for n in range(3, 22)]
    path = tmp / 'pool.v'
    for compact, provider in [(False, EXAMPLE / 'reference.vlib'), (True, fast)]:
        (tmp / 'reference.vlib').write_text(provider.read_text())
        (tmp / 'scan.vlib').write_text(client.read_text())
        for words, seed in cases:
            body = ['array data;', 'array answers;']
            body.extend(f'push data {x};' for x in words)
            body += [f'call accumulate(data, {seed}) then push answers;', 'drop answers;', 'drop data;']
            fixture(path, 'use "scan.vlib";', '\n'.join(body), steps=4096, cells=64)
            trace = invoke(cli, 'trace', path).splitlines()
            event, ledger = trace_event(trace, 'call accumulate(')
            answer, result, reserved, spent = calculate(words, seed, compact)
            require(f'words={result}' in event, event)
            charge = fields(event)
            require(charge['result'] == answer, event)
            require(charge['reserved'] == reserved and charge['spent'] == spent, event)
            require(charge['returned'] == reserved - spent, event)
            require(fields(ledger)['work'] == spent + 1, ledger)


def path_cost(cli, tmp):
    # The replacement is slower on zero, faster on one and preserves the
    # ceiling. Neither the initializer nor the suffix should be rebound.
    client = tmp / 'echo.vlib'
    provider = tmp / 'fast.vlib'
    body = """fn echo(word x) returns word steps infer ensures result == x {
      if x == 0 { return x; }
      return x + 0;
    }
    """
    suffix = """fn unchanged(word x) returns word steps infer { return x + 1; }
    fn edit(mut array data) returns word steps infer {
      let y = unchanged(0);
      for i in 0 .. len(data) {
        load data[i] into y;
        store data[i] echo(y);
        load data[i] into y;
      }
      return unchanged(y);
    }
    """
    replacement = body.replace('if x == 0', 'if x == 1')
    client.write_text(body + suffix)
    provider.write_text(replacement)
    report = invoke(cli, 'check', provider, '--against', client, '--scan', 'edit')
    require('verified edit' in report, report)
    check_charges(cli, tmp, client, body, replacement, suffix)


def check_charges(cli, tmp, client, body, replacement, suffix):
    path = tmp / 'path.v'
    for x in (0, 1, RADIX - 1):
        costs = []
        for code in (body, replacement):
            client.write_text(code + suffix)
            fixture(path, 'use "echo.vlib";', f"""
              array data; array out; push data {x};
              call edit(data) then push out;
              drop data; drop out;
            """)
            event, _ = trace_event(invoke(cli, 'trace', path).splitlines(), 'call edit(')
            require(f'words=[{x}]' in event and fields(event)['result'] == (x+1) % RADIX, event)
            costs.append(fields(event))
        before, after = costs
        require(before['reserved'] == after['reserved'], costs)
        require(after['spent'] - before['spent'] == {0: 2, 1: -2}.get(x, 0), costs)


def scope(cli, tmp):
    # A same-named public function in the root must not replace the
    # closed reference code used in another module's array declaration.
    private = """fn adjust(word x) returns word steps infer
      ensures result == x + 1 { return x + 1; }
    """
    shadow = private.replace('+ 1', '+ 2')
    (tmp / 'inner.vlib').write_text('export adjustAll;\n' + private + """
      fn adjustAll(mut array data, word x) steps infer {
        for i in 0 .. len(data) {
          load data[i] into x;
          store data[i] adjust(x);
        }
      }
    """)
    root = tmp / 'root.vlib'
    root.write_text('use "inner.vlib";\n' + shadow)
    candidate = tmp / 'provider.vlib'
    candidate.write_text(private)
    command = ('check', candidate, '--against', root, '--scan', 'adjustAll')
    report = invoke(cli, *command)
    require('1 leading scan,' in report, report)
    candidate.write_text(shadow)
    error = invoke(cli, *command, accept=False)
    require('adjust: candidate must preserve result ==' in error, error)
    # A provider's unexported implementation is unavailable for rebinding.
    candidate.write_text('export other;\n' + private + shadow.replace('adjust', 'other'))
    error = invoke(cli, *command, accept=False)
    require("no word function 'adjust'" in error, error)


def controls(cli, tmp):
    client = EXAMPLE / 'scan.vlib'
    source = (EXAMPLE / 'compact.vlib').read_text()
    candidate = tmp / 'words.vlib'

    def reject(code, reason, ref=client, name='accumulate'):
        candidate.write_text(code)
        invoke(cli, 'check', candidate)
        msg = invoke(cli, 'check', candidate, '--against', ref, '--scan', name, accept=False)
        require(reason in msg, msg)

    # The called word is nested inside the arguments to another call.
    reject(source[source.index('fn active'):], "no word function 'remaining'")
    reject(source.replace('ticks - 1', 'ticks - 2'), 'remaining: candidate must preserve result ==')
    # This call is buried in an eager store operand.
    reject(source.replace('ticks != 0', '0'), 'active: candidate must preserve result ==')
    # Losing a promise in the original rules out a proof, even if we can
    # inspect both bodies and they return identical words on the samples.
    ref = tmp / 'scan.vlib'
    ref.write_text(client.read_text())
    lib = (EXAMPLE / 'reference.vlib').read_text()
    (tmp / 'reference.vlib').write_text(lib.replace('ensures result == (x != 0)', ''))
    reject(source, "reference word 'active' has no exact result contract", ref)
    (tmp / 'reference.vlib').write_text(source)
    reject(lib, 'steps', ref)
    reject(source, 'no array function', client, 'absent')


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        compare(sys.argv[1])
        differential(sys.argv[1], Path(directory))
        controls(sys.argv[1], Path(directory))
        path_cost(sys.argv[1], Path(directory))
        scope(sys.argv[1], Path(directory))
