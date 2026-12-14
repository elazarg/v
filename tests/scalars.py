#!/usr/bin/env -S python3 -B
"""Compare the same word expression in pool, array and owning code."""
from pathlib import Path
import sys
import tempfile

from loan import check_array, fixture, receipt, reject, total
from selection_baseline import fields, trace_event
from shortlist import invoke, require


MAX = (1 << 32) - 1


def differential(cli, path):
    # The oracle gives the value and the number of expression nodes.
    cases = [
        ('x + y', MAX, 1, 0, 3),
        ('x - y', 0, 1, MAX, 3),
        ('x - y - 1', 1, 2, MAX - 1, 5),
        ('x + y * 2', 3, 4, 11, 5),
        ('(x * y) / 2', MAX, 2, MAX // 2, 5),
        ('(x + 1) / y', MAX, 2, 0, 5),
        ('x / y', MAX, 0, 0, 3),
        ('x / 0', MAX, 2, 0, 3),
        ('x % y', MAX, 0, MAX, 3),
        ('x % y', 13, 5, 3, 3),
        ('min(x - 1, y)', 0, 12, 12, 5),
        ('select(x, y, y * 2)', MAX, 7, 7, 6),
        ('select(x, y, y * 2)', 0, 7, 14, 6),
        ('select(x + 1 == 0, x, y) % 4', MAX, 1, 3, 10),
    ]
    for op, answer in zip(('==', '!=', '<', '<=', '>', '>='), (0, 1, 0, 0, 1, 1)):
        cases.append((f'x {op} y', MAX, 1, answer, 3))
    for expression, x, y, expected, cost in cases:
        declarations = f"""
  fn evaluate(mut array a, word x, word y) returns word steps infer {{
    return {expression};
  }}
  own fn record(array, word x, word y) returns array
  prove {{ grant <= {cost + 7}, extra_cells <= 0, frames <= 1; progress with 0 free_cells; }} {{
    word z = {expression};
    commit(z); match {{ ok {{}} short {{}} }}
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
        budget = 22 + 3*cost
        fixture(path, declarations, body, steps=budget, cells=3, frames=1)
        lines = invoke(cli, 'trace', path).splitlines()
        event, ledger = trace_event(lines, 'set x ')
        require(fields(event)['value'] == expected and fields(ledger)['work'] == cost + 1, event)
        require(fields(ledger)['cells'] == 2, ledger)
        event, _ = trace_event(lines, 'call evaluate(')
        require(fields(event)['result'] == expected and fields(event)['spent'] == cost + 1, event)
        receipt(lines, 'record', need=cost+7, spent=cost+7, returned=0, cells=2)
        check_array(lines, 'drop a ', [expected], 1)
        total(lines, free=0, work=budget)


def pool_conditions(cli, path):
    body = """
  word x = 4294967296 / 2;
  word y = 2;
  if x > y { set x = x * y; } else {};
  if x { set x = 3; } else { set x = 7; };
  if 4294967296 == 4294967296 { set y = 4; } else {};
  drop x; drop y;
"""
    fixture(path, '', body, steps=24, cells=2, frames=0)
    lines = invoke(cli, 'trace', path).splitlines()
    trace_event(lines, 'drop x value=7 ')
    trace_event(lines, 'drop y value=4 ')
    total(lines, free=0, work=24)
    for expr, error in (
        ('min(5, 4294967296 + 1)', 'word operand 4294967296 exceeds'),
        ('select(1, 0, 4294967296)', 'word operand 4294967296 exceeds'),
        ('select(1, 0, missing)', "no live handle 'missing'"),
    ):
        fixture(path, '', f'word x = {expr}; drop x;')
        reject(cli, path, error)


def pool_arguments(cli, path):
    # Three cells are all live before either call. Both arguments read
    # the incoming owner. The named source word survives both transfers.
    declarations = """
  fn identity(mut array dst, word value) returns word steps infer { return value; }
  own fn write(array, word value) returns array {
    commit(value); match { ok {} short {} }
  }
"""
    body = """
  array a; push a 0;
  word x = 4294967295;
  call identity(a, word x + len(a));
  let a = call write(a, word (x + len(a)) + 7);
  drop x; drop a;
"""
    fixture(path, declarations, body, steps=24, cells=3, frames=1)
    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, 'call identity(a, 0)')
    require(fields(event)['reads'] == 3 and fields(ledger)['work'] == 6, event)
    receipt(lines, 'write', need=6, spent=6, returned=0, cells=3, reads=5)
    trace_event(lines, 'drop x value=4294967295 ')
    check_array(lines, 'drop a ', [7], 1)
    total(lines, free=0, work=24)
    for initial, need in ((10, 6), (21, 11)):
        fixture(path, declarations, body, steps=initial, cells=3, frames=1)
        reject(cli, path, f'need {need} free steps, only {need - 1} guaranteed')
    for bad in ('call identity(a, word 4294967296 + 1);',
                'let a = call write(a, word select(0, 4294967296, 1));'):
        fixture(path, declarations, f'array a; {bad} drop a;')
        reject(cli, path, 'word operand 4294967296 exceeds')


def branches(cli, path):
    # Existing direct tests keep their zero/positive facts and cost one.
    for test, cost, take in [('x == 0', 1, False), ('0 != x', 1, True), ('x', 1, True),
                             ('x == 1', 4, True), ('x - 2 > 1', 6, True),
                             ('min(1, len(self)) - 1', 6, False)]:
        declarations = f"""
  own fn flag(array, word x) returns array
  prove {{ grant <= {cost+6}, frames <= 1; }} {{
    if {test} {{ commit(7); }} else {{ commit(8); }}
    match {{ ok {{}} short {{}} }}
  }}
"""
        body = 'array log; push log 5; let log = call flag(log, 1); drop log;'
        fixture(path, declarations, body, steps=cost+10, cells=2, frames=1)
        lines = invoke(cli, 'trace', path).splitlines()
        check_array(lines, 'drop log ', [7 if take else 8], 1)
        total(lines, free=0, work=cost+10)
        fixture(path, declarations.replace(f'grant <= {cost+6}', f'grant <= {cost+5}'))
        reject(cli, path, 'grant: cannot prove')


def bounds(cli, path):
    # Comparison results and both choices here are bounded by one.
    reserve = """
  own fn maybe(array, word x, word y) returns array
  prove { grant <= capacity + 12, frames <= 1; } {
    word n = x < y;
    reserve n; match { ready { fill x; } refused {} }
  }
"""
    fixture(path, reserve)
    invoke(cli, 'check', path)
    for choice in ('select(x < y, 1, 0)', 'select(x < y, 0, 1)'):
        fixture(path, reserve.replace('x < y', choice).replace('capacity + 12', 'capacity + 15'))
        invoke(cli, 'check', path)
    fixture(path, reserve.replace('x < y', 'x - y'))
    reject(cli, path, 'grant: cannot prove')
    for statement, error in (
        ('word z = len(self) - 1;', 'word operand needs a word bound'),
        ('word z = min(7, len(self) + 1);', 'word operand needs a word bound'),
        ('word z = select(1, 0, len(self));', 'word operand needs a word bound'),
        ('word z = select(1, 2, missing);', "unknown word 'missing'"),
        ('if x > 3 { commit(x); } else {}', 'expected'),
        ('if x + 1 { word z = x; } else {} commit(z);', "unknown word 'z'"),
    ):
        fixture(path, f'own fn bad(array, word x) returns array {{ {statement} }}')
        reject(cli, path, error)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        for check in differential, pool_conditions, pool_arguments, branches, bounds:
            check(Path(sys.argv[1]), Path(tmp) / 'scalar.v')
    print('Scalar values, charges, branches and word bounds passed.')
