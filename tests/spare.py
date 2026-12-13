#!/usr/bin/env -S python3 -B
"""Check public spare-capacity bounds on individual owners."""

import argparse
from pathlib import Path
import tempfile

from loan import check_array, check_summary, fixture, reject
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


IMPORT = 'use "spare-retry.vlib";'

ROUTED = """
  exits Routed { Retained((array, array), array); Unavailable((array, array), array); }

  own fn routeSpare((array, array), array) returns Routed
  prove { on Retained spare first.second >= 3; } {
    first { call settleSpare(7); }
    match first {
      Both { wrap Routed.Unavailable; }
      Kept {
        reorder ((a, b), c) to ((b, a), c);
        first { second { borrow addOne(); } }
        wrap Routed.Retained;
      }
      Other { wrap Routed.Retained; }
      Neither { wrap Routed.Unavailable; }
    }
  }

  own fn finishRouted(Routed) returns ((array, array), array) {
    match {
      Retained { first { second { reserve 3; match { ready { fill 8; } refused {} } } } }
      Unavailable {}
    }
  }

  fn addOne(mut array buf) steps infer {
    for value in buf { set value = value + 1; }
  }
"""

JOINED = """
  exits Joined { Retained(array); Refused(array); }

  own fn joinedSpare(array, word small) returns Joined
  prove { on Retained spare >= 3; } {
    if small == 0 { reserve 4; } else { reserve 3; }
    match {
      ready {
        cancel;
        commit(44);
        match { ok {} short {} }
        wrap Joined.Retained;
      }
      refused { wrap Joined.Refused; }
    }
  }

  own fn unchanged(array) returns array
  prove { spare >= 0; grant <= 1; } {}

  own fn forgetSpare(array, array) returns (array, array)
  prove { spare first >= 0; spare second >= 0; } {
    call settleSpare(7);
    match { Both {} Kept {} Other {} Neither {} }
  }
"""


def check_example(cli):
    example = LIBRARY / 'spare-retry.v'
    checked = check_summary(cli, example, cells=5, frames=2)
    for row in ('on SpareSettlement.Kept verified spare first >= 3',
                'on SpareSettlement.Other verified spare second >= 3'):
        require(checked.count(f'  {row}\n') == 2, checked)

    trace = invoke(cli, 'trace', example)
    require(trace == example.with_suffix('.out').read_text(), 'spare-retry trace changed')
    lines = trace.splitlines()
    for call, settlement in (('settleSpare((a, b), 7)', 'leftSettlement'),
                             ('settleSpareRight((c, d), 7)', 'rightSettlement')):
        _, ledger = trace_event(lines, f'call {call} -> {settlement} ')
        require(fields(ledger)['cells'] == 5 and fields(ledger)['held'] == 0, ledger)
        _, ledger = trace_event(lines, f'call retrySpare({settlement}, 8) ')
        require(fields(ledger)['cells'] == 5 and 'during=' not in ledger, ledger)
    for name, words in (('a', [8, 8, 8]), ('b', []), ('c', []), ('d', [8, 8, 8])):
        check_array(lines, f'drop {name} ', words, len(words))


def check_transport(cli, path):
    body = """
      array a; push a 9;
      array b; push b 2;
      array c;
      let routed = call routeSpare((a, b), c);
      array ballast;
      let ((b, a), c) = call finishRouted(routed);
      drop a; drop b; drop c; drop ballast;
    """
    fixture(path, f'{IMPORT}\n{ROUTED}', body, cells=9)
    checked = invoke(cli, 'check', path)
    require('  on Routed.Retained verified spare first.second >= 3\n' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    _, ledger = trace_event(lines, 'array ballast ')
    require(fields(ledger)['cells'] == 9, ledger)
    _, ledger = trace_event(lines, 'call finishRouted(')
    require(fields(ledger)['cells'] == 9 and 'during=' not in ledger, ledger)
    check_array(lines, 'drop a ', [10, 8, 8, 8], 4)
    check_array(lines, 'drop b ', [2], 1)
    check_array(lines, 'drop c ', [], 0)

    fixture(path, f'{IMPORT}\n{ROUTED.replace("first.second >= 3", "first.first >= 3")}')
    reject(cli, path, 'cannot prove spare')


def check_join(cli, path):
    fixture(path, f'{IMPORT}\n{JOINED}')
    checked = invoke(cli, 'check', path)
    for row in ('on Joined.Retained verified spare >= 3', 'all exits verified spare >= 0',
                'all exits verified spare first >= 0', 'all exits verified spare second >= 0'):
        require(f'  {row}\n' in checked, checked)

    for before, after in (('on Retained spare >= 3', 'on Retained spare >= 4'),
                          ('spare first >= 0', 'spare first >= 3'),
                          ('spare second >= 0', 'spare second >= 3')):
        fixture(path, f'{IMPORT}\n{JOINED.replace(before, after)}')
        reject(cli, path, 'cannot prove spare')


def check_contract_boundary(cli, path):
    # The provider can promise less than its implementation delivers.
    # Only a sufficient public promise rules out the expensive fallback.
    provider = path.with_name('allowance.vlib')
    source = """
  exits Allowance { Granted(array); Declined(array); }
  own fn prepareSpace(array) returns Allowance
  prove { on Granted spare >= 3; } {
    reserve 3;
    match {
      ready { cancel; wrap Allowance.Granted; }
      refused { wrap Allowance.Declined; }
    }
  }
"""
    client = """
  use "allowance.vlib";
  own fn useSpace(array) returns array
  prove { grant <= capacity + 16, extra_cells <= 2*capacity + 3; } {
    call prepareSpace();
    match {
      Granted {
        reserve 3;
        match {
          ready { fill 7; }
          refused { reserve 1000; match { ready { cancel; } refused {} } }
        }
      }
      Declined {}
    }
  }
"""
    body = 'array a; let a = call useSpace(a); drop a;'
    provider.write_text(source)
    fixture(path, client, body, cells=4)
    checked = invoke(cli, 'check', path)
    require('own useSpace(array) returns array grant at_most capacity + 16 '
            'extra_cells at_most max(2*capacity, capacity + 3) frames 2' in checked, checked)
    check_array(invoke(cli, 'trace', path).splitlines(), 'drop a ', [7, 7, 7], 3)

    # Smaller requests work too, including zero. The spare slots remain
    # part of the array's capacity when the caller fills a shorter run.
    for width in range(3):
        fixture(path, client.replace('reserve 3;', f'reserve {width};'), body, cells=4)
        check_array(invoke(cli, 'trace', path).splitlines(), 'drop a ', [7] * width, 3)

    fixture(path, client.replace('reserve 3;', 'reserve 4;'), body, cells=4)
    reject(cli, path, 'cannot prove')
    fixture(path, client, body, cells=4)
    provider.write_text(source.replace('spare >= 3', 'spare >= 2'))
    reject(cli, path, 'cannot prove')
    # A 2-slot promise still justifies a 2-slot call.
    fixture(path, client.replace('reserve 3;', 'reserve 2;'), body, cells=4)
    check_array(invoke(cli, 'trace', path).splitlines(), 'drop a ', [7, 7], 3)
    provider.write_text(source.replace('spare >= 3', 'spare >= 4'))
    reject(cli, path, 'cannot prove spare')


def check_invalid_claims(cli, path):
    provider = path.with_name('spare-retry.vlib')
    source = provider.read_text()
    variants = (
        ('on Kept spare first >= 3', 'on Kept spare second >= 3', 'cannot prove spare'),
        ('on Other spare second >= 3', 'on Other spare second >= 4', 'cannot prove spare'),
        ('first { cancel; }', 'first { fill marker; }', 'cannot prove spare'),
        ('on Kept spare first >= 3', 'on Kept spare >= 3', 'spare requires an array'),
        ('on Kept spare first >= 3', 'on Missing spare first >= 3', 'unknown exit'),
    )
    fixture(path, IMPORT)
    for before, after, error in variants:
        updated = source.replace(before, after, 1)
        require(updated != source, f'missing fixture text {before!r}')
        provider.write_text(updated)
        reject(cli, path, error)

    fixture(path, """
      linear Hidden { Buffer(array); }
      own fn hide(array) returns Hidden
      prove { on Buffer spare >= 0; } { wrap Hidden.Buffer; }
    """)
    reject(cli, path, 'not a public exit')

    fixture(path, '''
      exits Choice { Used(array); Other(array); }
      own fn hidden(array) returns Choice
      prove { on Other spare >= 1; } { wrap Choice.Used; }
    ''')
    reject(cli, path, 'spare requires a reachable exit')

    for claim, error in (
        ('spare first.middle >= 0', "expected 'first' or 'second'"),
        ('spare first 0', "expected '>='"),
        ('spare first >=', 'expected a natural number or word parameter name'),
        ('spare first.second >= 0', 'spare path requires a pair'),
        ('spare first >= 4294967296', 'exceeds 4294967295'),
        ('spare first >= missing', "unknown word 'missing'"),
    ):
        fixture(path, f'own fn bad(array, array) returns (array, array) prove {{ {claim}; }} {{}}')
        reject(cli, path, error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_example(cli)
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'spare.v'
        path.with_name('spare-retry.vlib').write_text((LIBRARY / 'spare-retry.vlib').read_text())
        check_transport(cli, path)
        check_join(cli, path)
        check_contract_boundary(cli, path)
        check_invalid_claims(cli, path)
    print('Public spare-capacity checks passed.')


if __name__ == '__main__':
    main()
