#!/usr/bin/env -S python3 -B
"""Check named word functions and their prices through the CLI."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from textwrap import dedent

from loan import check_array, fixture, receipt, reject, total
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, invoke, require


FUNCTIONS = """
  fn double(word x) returns word steps at_most 4 { return x + x; }
  fn firstWord(word x, word y) returns word steps at_most 20 { return x; }
  fn combine(word x, word y) returns word steps infer {
    return firstWord(double(x + y), y);
  }
"""


def check_example(cli):
    source = LIBRARY / 'temperature-offset.v'
    trace = invoke(cli, 'trace', source)
    require(trace == source.with_suffix('.out').read_text(), trace)
    lines = trace.splitlines()
    check_array(lines, 'drop history ', [1, 21], 2)
    check_array(lines, 'drop latest ', [24], 1)
    trace_event(lines, 'drop threshold value=28 ')


def check_prices(cli, path):
    # The duplicated argument costs three once. The unused five-tick
    # argument still contributes to the call, and a loose cap adds no work.
    for expression, x, y, value, cost in (
        ('double(x + 1)', 2147483647, 0, 0, 7),
        ('firstWord(x, y * 3 + 1)', 7, 4, 7, 8),
        ('combine(x, y)', 4294967295, 3, 4, 13),
    ):
        declarations = FUNCTIONS + f"""
          fn evaluate(mut array a, word x, word y) returns word steps infer {{
            return {expression};
          }}
          own fn record(array, word x, word y) returns array
          prove {{ grant <= {cost + 7}, extra_cells <= 0, frames <= 1; }} {{
            word result = {expression};
            commit(result); match {{ ok {{}} short {{}} }}
          }}
        """
        body = f"""
          word x = {x}; word y = {y};
          set x = {expression};
          drop x; drop y;
          array a; push a 0;
          call evaluate(a, {x}, {y}) then word z; drop z;
          let a = call record(a, {x}, {y}); drop a;
        """
        budget = 22 + 3 * cost
        fixture(path, declarations, body, steps=budget, cells=3, frames=1)
        lines = invoke(cli, 'trace', path).splitlines()
        event, ledger = trace_event(lines, 'set x ')
        require(fields(event)['value'] == value and fields(ledger)['work'] == cost + 1, event)
        event, _ = trace_event(lines, 'call evaluate(')
        require(fields(event)['result'] == value and fields(event)['spent'] == cost + 1, event)
        receipt(lines, 'record', need=cost + 7, spent=cost + 7, returned=0, cells=2)
        check_array(lines, 'drop a ', [value], 1)
        total(lines, free=0, work=budget)

    # A nested pool call needs no frame, including for a zero-argument helper.
    declarations = FUNCTIONS + 'fn ten() returns word steps infer { return 10; }'
    body = 'word x = double(ten()); drop x;'
    fixture(path, declarations, body, steps=8, cells=1, frames=0)
    lines = invoke(cli, 'trace', path).splitlines()
    trace_event(lines, 'drop x value=20 ')
    total(lines, free=0, work=8)
    fixture(path, declarations, body, steps=6, cells=1, frames=0)
    reject(cli, path, 'need 7 free steps, only 6 guaranteed')


def check_arguments(cli, path):
    own = """
      own fn record(array) returns array {
        commit(firstWord(7, len(self))); match { ok {} short {} }
      }
    """
    fixture(path, FUNCTIONS + own)
    reject(cli, path, 'word operand needs a word bound')
    fixture(path, FUNCTIONS + own.replace('len(self)', 'min(len(self), 1)'),
            'array a; push a 0; let a = call record(a); drop a;')
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop a ', [7], 1)

    for argument, error in (
        ('4294967296', 'word operand 4294967296 exceeds'),
        ('missing', "no live handle 'missing'"),
    ):
        fixture(path, FUNCTIONS, f'word x = firstWord(7, {argument}); drop x;')
        reject(cli, path, error)


def check_modules(cli, path):
    path.with_name('sensor.vlib').write_text(dedent('''\
        export calibrate;
        fn offset(word x) returns word steps infer { return x + 3; }
        fn calibrate(word x) returns word steps infer { return offset(x + 2); }
        '''))
    facade = path.with_name('interface.vlib')
    facade.write_text('use "sensor.vlib"; export calibrate;\n')
    summary = invoke(cli, 'check', facade)
    require('calibrate(word x) returns word steps 8 inline' in summary and 'offset' not in summary,
            summary)
    imports = 'use "interface.vlib";'
    declarations = imports + 'fn offset(word x) returns word steps infer { return x + 100; }'
    fixture(path, declarations, 'word x = calibrate(7) + offset(7); drop x;', frames=0)
    lines = invoke(cli, 'trace', path).splitlines()
    trace_event(lines, 'drop x value=119 ')
    fixture(path, imports, 'word x = offset(7); drop x;')
    reject(cli, path, "unknown word function 'offset'")
    # Two import routes to one definition share it. A sibling declaration
    # must neither replace that definition nor satisfy an unresolved call.
    fixture(path, imports + 'use "sensor.vlib";', 'word x = calibrate(7); drop x;')
    trace_event(invoke(cli, 'trace', path).splitlines(), 'drop x value=12 ')
    sibling = path.with_name('sibling.vlib')
    sibling.write_text('fn calibrate(word x) returns word steps infer { return x; }')
    fixture(path, imports + 'use "sibling.vlib";')
    reject(cli, path, "duplicate word function 'calibrate'")
    sibling.write_text('fn other(word x) returns word steps infer { return calibrate(x); }')
    reject(cli, path, "unknown word function 'calibrate'")


def check_preflight(cli, path):
    # A small program can describe a large computation. The pool checks
    # its price before reading even the first (deliberately absent) word.
    decl = 'fn h0(word x) returns word steps infer { return x; }\n'
    price = 2
    for i in range(16):
        decl += (f'fn h{i+1}(word x) returns word steps infer {{ '
                 f'return h{i}(x) + h{i}(x); }}\n')
        price = 2 * (price + 1) + 2
    decl += 'fn consume(mut array a, word x) steps infer {}'
    for body, need in (
        ('word z = h16(absent); drop z;', price + 2),
        ('if h16(absent) {} else {};', price + 2),
        ('if h16(absent) == 0 {} else {};', price + 2),
        ('call consume(a, word h16(absent));', price + 1),
    ):
        fixture(path, decl, body, steps=1)
        reject(cli, path, f'need {need} free steps, only 1 guaranteed')

    for kind in ('array', 'queue'):
        fixture(path, decl, f'{kind} a; push a h16(absent); drop a;', steps=1)
        reject(cli, path, f'need {price + 1} free steps, only 0 guaranteed')

        # A successful push charges the argument once, including in the audit.
        fixture(path, FUNCTIONS, f'{kind} a; push a double(3); drop a;')
        action, ledger = trace_event(invoke(cli, 'trace', path).splitlines(), 'push a 6 ')
        require(fields(action)['reads'] == 5, action)
        require(fields(ledger)['work'] == 5 + (2 if kind == 'array' else 1), ledger)

    # All call sites must link even if a pool never selects the branch.
    fixture(path, FUNCTIONS, 'if 0 { word out = double(1, 2); drop out; } else {};')
    reject(cli, path, 'wrong number of arguments')


def check_scopes(cli, path):
    # A helper may choose a checked address, a word branch and the edit.
    body = """
      fn edit(mut array a, word x) steps infer {
        repeat 1 {
          if index i = double(x) in a {
            if double(x) { store a[i] double(4); }
          }
          next;
        }
      }
    """
    fixture(path, FUNCTIONS + body,
            'array a; push a 1; push a 2; push a 3; call edit(a, 1); drop a;')
    check_array(invoke(cli, 'trace', path).splitlines(), 'drop a ', [1, 2, 8], 4)
    for extra, error in (
        ('fn double(mut array a) steps infer {}', "duplicate function 'double'"),
        ('fn double() returns word steps infer { return 1; }', 'duplicate word function'),
        ('fn min() returns word steps infer { return 1; }', 'built-in'),
        ('fn f(word x, word x) returns word steps infer { return 1; }', 'must be distinct'),
    ):
        fixture(path, FUNCTIONS + extra)
        reject(cli, path, error)

    lib = LIBRARY / 'temperature-offset.vlib'
    price = invoke(cli, 'price', lib, 'offsetTemperature', 'auto', '4', '0')
    require('target steps exact 4 frames 0 (inline)' in price, price)
    failure = subprocess.run([cli, 'price', lib, 'offsetTemperature', 'auto', '3', '0'],
                             capture_output=True, text=True)
    require(failure.returncode and 'cannot prove 4 ≤ 3' in failure.stderr, failure)


def check_rejections(cli, path):
    for expression, error in (
        ('missing(1)', "unknown word function 'missing'"),
        ('double()', 'wrong number of arguments'),
        ('double(1, 2)', 'wrong number of arguments'),
    ):
        fixture(path, FUNCTIONS, f'word x = {expression}; drop x;')
        reject(cli, path, error)

    for declaration, error in (
        ('fn bad(word x) returns word steps infer { return y; }', "unknown word 'y'"),
        ('fn bad(word x) returns word steps infer { return 4294967296; }', 'exceeds 4294967295'),
        ('fn bad(word x) returns word steps infer { return bad(x); }',
         "unknown word function 'bad' (calls require an earlier declaration)"),
        ('fn bad(word x) returns word steps at_most 3 { return x + x; }',
         'cannot prove 4 ≤ 3 (including return)'),
    ):
        fixture(path, declaration)
        reject(cli, path, error)


if __name__ == '__main__':
    cli = Path(sys.argv[1])
    check_example(cli)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / 'word-functions.v'
        for check in (check_prices, check_arguments, check_modules, check_preflight, check_scopes, check_rejections):
            check(cli, path)
    print('Named word function values, prices, scope and errors passed.')
