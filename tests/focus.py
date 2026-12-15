#!/usr/bin/env -S python3 -B
"""Check ownership effects across products, permutation and nested alternatives."""

import argparse
from math import prod
from pathlib import Path
import re
import subprocess
import tempfile

from loan import check_array, check_summary, fixture, receipt, reject, total
from selection_baseline import fields, trace_event
from shortlist import ROOT, invoke, require


def exit_prices(checked, name, **values):
    def evaluate(bound):
        alternatives = bound[4:-1].split(', ') if bound.startswith('max(') else [bound]
        return max(sum(prod(int(factor) if factor.isdecimal() else values[factor]
                            for factor in term.split('*'))
                       for term in polynomial.split(' + '))
                   for polynomial in alternatives)

    block = ('\n' + checked).split(f'\nown {name}(', 1)[1].split('\nown ', 1)[0]
    rows = re.findall(r'^  on (\S+) grant at_most (.+) extra_cells at_most .+ '
                      r'net_debit at_most (.+) growth at_most .+$', block, re.MULTILINE)
    return {tag: (evaluate(grant), evaluate(debit)) for tag, grant, debit in rows}


def require_cheaper(prices, lower, higher):
    low_grant, low_debit = prices[lower]
    high_grant, high_debit = prices[higher]
    require(low_grant < high_grant and low_debit < high_debit,
            f'expected lower grant and debit for {lower} than {higher}: {prices}')


def check_reorder(cli, path):
    fixture(path, """
      own fn make(array) returns reservation { reserve 2; }
      own fn swap(reservation, array) returns (array, reservation) {
        reorder (req, spare) to (spare, req);
      }
      own fn finish(reservation) returns array { match { ready { fill 7; } refused {} } }
    """, """
      array a; array b;
      let ticket = call make(a);
      let (b, ticket) = call swap(ticket, b);
      let a = call finish(ticket);
      drop a; drop b;
    """, cells=4, steps=13, frames=1)
    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, 'call swap(')
    require(fields(event) == dict(need=2, spent=2, returned=0, held=3), event)
    require(fields(ledger)['cells'] == 4 and fields(ledger)['held'] == 3, ledger)
    check_array(lines, 'drop a ', [7, 7], 2)
    check_array(lines, 'drop b ', [], 0)
    total(lines, free=0, work=13)
    for shape, stmt, error in (
        ('array', 'x to x', 'reorder requires a pair'),
        ('array, array', '(x, x) to (x, x)', 'duplicate owner in reorder source'),
        ('array, array', '(x, y) to (y, y)', "unknown or repeated owner 'y'"),
        ('array, array', '(x, y) to (x, z)', "unknown or repeated owner 'z'"),
        ('array, array', 'p to (x, y)', 'expected a pair of owner handles'),
        ('array, array', '(x, y) to x', 'reorder target must be a pair'),
        ('array, (array, array)', '(x, (y, z)) to (y, x)', 'target must use every owner'),
        ('Box, array', '((x, y), z) to (x, (y, z))', "expected a single handle for 'Box'"),
    ):
        fixture(path, 'linear Box { Inside(array, array); }\n'
                f'own fn bad({shape}) returns array {{ reorder {stmt}; }}')
        reject(cli, path, error)


FOCUS = """
  exits Attempt { Hit(array); Miss(array); }
  exits Envelope { Empty(array); Ticket(Attempt); }
  exits Routed { Hit((array, array), array); Miss((array, array), array); }
  exits Both { All(array, array); LeftOnly(array, array); RightOnly(array, array); None(array, array); }

  own fn delay(array) returns array {}
  own fn attempt(array, word count, word marker) returns Attempt {
    reserve count;
    match {
      ready { fill marker; call delay(); wrap Attempt.Hit; }
      refused { wrap Attempt.Miss; }
    }
  }
  own fn enclose(array, word count) returns Envelope {
    call attempt(count, 7);
    wrap Envelope.Ticket;
  }
  own fn route((array, array), array, word count) returns Routed {
    first { second { call enclose(count); } }
    reorder ((left, ticket), right) to ((right, left), ticket);
    match second {
      Empty { wrap Routed.Miss; }
      Ticket { match second { Hit { wrap Routed.Hit; } Miss { wrap Routed.Miss; } } }
    }
  }
  own fn openRoute(Routed) returns ((array, array), array) {
    match { Hit {} Miss { first {} } }
  }
  own fn routeBoth(array, array, word count) returns Both {
    first { call attempt(count, 7); }
    second { call attempt(count, 9); }
    match first {
      Hit { match second { Hit { wrap Both.All; } Miss { wrap Both.LeftOnly; } } }
      Miss { match second { Hit { wrap Both.RightOnly; } Miss { wrap Both.None; } } }
    }
  }
  own fn openBoth(Both) returns (array, array) {
    match {
      All {}
      LeftOnly { first {} }
      RightOnly { first {} second {} }
      None { first {} second {} first {} }
    }
  }
"""


def check_focus(cli, path):
    steps = 96
    route_body = '''array a; array b; array c; push a 11;
      let result = call route((a, b), c, 1);
      let ((c, a), b) = call openRoute(result);
      drop a; drop b; drop c;'''
    for cells, spent, opened, words in ((4, 14, 3, []), (5, 16, 2, [7])):
        fixture(path, FOCUS, route_body, steps=steps, cells=cells, frames=4)
        # Dispatch reserves the hit path before learning whether growth fits.
        checked = check_summary(cli, path, cells=cells, frames=4)
        prices = exit_prices(checked, 'route', capacity=3, count=1)
        require_cheaper(prices, 'Routed.Miss', 'Routed.Hit')
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'route', need=spent, spent=spent, returned=0, cells=cells)
        receipt(lines, 'openRoute', need=opened, spent=opened, returned=0, cells=cells)
        for name, expected in (('a', [11]), ('b', words), ('c', [])):
            check_array(lines, f'drop {name} ', expected, len(expected))
        work = 8 + spent + opened
        total(lines, free=steps-work, work=work)

        # Three array headers and a two-step push precede the gated call.
        fixture(path, FOCUS, route_body, steps=5+spent-1, cells=cells, frames=4)
        reject(cli, path, f'need {spent} free steps, only {spent-1} guaranteed')

    # The same reservation count can fit one sibling and fail on the other.
    # In the right-only case its existing capacity is available even at the pool limit.
    left_focus = 'first { call attempt(count, 7); }'
    right_focus = 'second { call attempt(count, 9); }'
    reversed_focus = FOCUS.replace(f'{left_focus}\n    {right_focus}',
                                   f'{right_focus}\n    {left_focus}')
    for cells, declarations, seed, tag, left, right, spent, opened in (
        (2, FOCUS, '', 'None', [], [], 16, 5),
        (3, FOCUS, '', 'LeftOnly', [7], [], 18, 3),
        (3, FOCUS, 'push b 99; pop b;', 'RightOnly', [], [9], 18, 4),
        (3, reversed_focus, '', 'RightOnly', [], [9], 18, 4),
        (4, FOCUS, '', 'All', [7], [9], 20, 2),
    ):
        body = f'''array a; array b; {seed}
          let result = call routeBoth(a, b, 1);
          let (a, b) = call openBoth(result);
          drop a; drop b;'''
        fixture(path, declarations, body, steps=steps, cells=cells, frames=3)
        checked = check_summary(cli, path, cells=cells, frames=3)
        prices = exit_prices(checked, 'routeBoth', capacity=cells-1, count=1)
        if tag in ('LeftOnly', 'RightOnly'):
            require_cheaper(prices, 'Both.None', f'Both.{tag}')
            require_cheaper(prices, f'Both.{tag}', 'Both.All')
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'routeBoth', need=spent, spent=spent, returned=0, cells=cells)
        receipt(lines, 'openBoth', need=opened, spent=opened, returned=0, cells=cells)
        check_array(lines, 'drop a ', left, len(left))
        check_array(lines, 'drop b ', right, len(right))
        work = 4 + (3 if seed else 0) + spent + opened
        total(lines, free=steps-work, work=work)


def check_focus_zero(cli, path):
    for side in ('first', 'second'):
        declarations = f'''
          own fn delay(array) returns array {{}}
          own fn write(array, array, word count) returns (array, array) {{
            {side} {{ reserve count; }}
            match {side} {{
              ready {{ {side} {{ fill 7; }} }}
              refused {{ {side} {{ call delay(); }} }}
            }}
          }}'''
        body = '''array a; array b;
          let (a, b) = call write(a, b, 0);
          drop a; drop b;'''
        fixture(path, declarations, body, steps=10, cells=2, frames=1)
        check_summary(cli, path, cells=2, frames=1)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'write', need=6, spent=6, returned=0, cells=2)
        total(lines, free=0, work=10)

        fixture(path, declarations, body.replace(', 0)', ', 1)'), steps=10, cells=2, frames=1)
        reject(cli, path, 'dispatch needs 2 frames, capacity 1')


def check_product_entry(cli, path):
    # The caller supplies the actual product, so only the active tag
    # should determine the frame gate. No word or allocation test is involved.
    declarations = """
      exits Route { Fast(array); Slow(array); }
      own fn make(array) returns Route { wrap Route.Fast; }
      own fn deep(array, array) returns (array, array) {}
      own fn run(array, Route) returns (array, array) {
        match second { Fast {} Slow { call deep(); } }
      }
    """
    body = """array a; array b;
      let route = call make(b);
      let (a,b) = call run(a,route);
      drop b; drop a;"""
    fixture(path, declarations, body, steps=8, cells=2, frames=1)
    check_summary(cli, path, cells=2, frames=1)
    total(invoke(cli, 'trace', path).splitlines(), free=0, work=8)
    slow = declarations.replace('wrap Route.Fast', 'wrap Route.Slow')
    fixture(path, slow, body, steps=9, cells=2, frames=1)
    reject(cli, path, 'dispatch needs 2 frames, capacity 1')
    fixture(path, slow, body, steps=9, cells=2, frames=2)
    check_summary(cli, path, cells=2, frames=2)
    total(invoke(cli, 'trace', path).splitlines(), free=0, work=9)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'focus.v'
        check_reorder(cli, path)
        check_focus(cli, path)
        check_focus_zero(cli, path)
        check_product_entry(cli, path)
    print('Product and sum composition checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
