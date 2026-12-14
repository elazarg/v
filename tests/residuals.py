#!/usr/bin/env -S python3 -B
"""Check that published refunds and released scratch can fund later calls."""

import argparse
from pathlib import Path
import shutil
import tempfile

from loan import check_array, check_summary, fixture, reject, total
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


EXAMPLE = LIBRARY / 'recheck.v'
PROVIDER_GROWTH = 'frames <= 6, growth <= 0;'
REFUSAL_DEBIT = 'on Full extra_cells <= 0, net_debit <= 5;'

REFUSAL = """
  exits Space { Room(pending); Full(array); }
  own fn request(array, word size) returns Space
  prove {
    grant <= capacity + size + 5, extra_cells <= 2*capacity + size, frames <= 1;
    on Full extra_cells <= 0, net_debit <= 5;
  } {
    reserve size;
    match {
      ready { wrap Space.Room; }
      refused { wrap Space.Full; }
    }
  }
  own fn recover(array) returns array
  prove { grant <= capacity + 11; } {
    call contract request(4);
    match {
      Room { cancel; }
      Full {
        reserve 1;
        match { ready { fill 7; } refused {} }
      }
    }
  }
"""

REFUSAL_BODY = """
  array a;
  push a 19;
  let a = call recover(a);
  drop a;
"""

GLOBAL_DEBIT = """
  own fn stage(array, word size) returns array
  prove { grant <= 12, extra_cells <= 0, frames <= 1, net_debit <= 1; } {}
  own fn stageTwice(array) returns array
  prove { grant <= 14; } {
    call contract stage(0);
    call contract stage(0);
  }
"""

GUARDED = """
  own fn plan(array, word size) returns array
  prove { when size == 0 net_debit <= 2, growth <= 0; } {
    if size == 0 {} else {
      reserve size;
      match { ready { fill 7; } refused {} }
    }
  }
"""


def check_scratch(cli, folder):
    for name in ('parcel-audit', 'audit', 'shortlist', 'heap', 'descent', 'parcel-report'):
        shutil.copyfile(LIBRARY / f'{name}.vlib', folder / f'{name}.vlib')
    client = folder / EXAMPLE.name
    provider = client.with_suffix('.vlib')
    source = EXAMPLE.with_suffix('.vlib').read_text()
    shutil.copyfile(EXAMPLE, client)
    provider.write_text(source)

    checked = check_summary(cli, client, cells=23, frames=7)
    require('uses contract auditParcel' in checked, checked)
    require('on ParcelAudit.LowFull verified net_debit <= 30' in checked, checked)
    require('verified extra_cells <= 3*capacity + 8, growth <= 0' in checked, checked)
    expected = EXAMPLE.with_suffix('.out').read_text()
    trace = invoke(cli, 'trace', client)
    require(trace == expected, 'recheck trace changed')
    check_array(trace.splitlines(), 'drop strict ', [2, 23], 2)
    check_array(trace.splitlines(), 'drop loose ', [1, 6], 2)

    # The same guarantee can be published separately for each possible exit.
    exits = ('Ready', 'Short', 'HighFull')
    exit_growth = ''.join(f'  on {tag} growth <= 0;\n' for tag in exits)
    provider.write_text(source.replace(PROVIDER_GROWTH, 'frames <= 6;')
                        .replace('  on LowFull net_debit <= 30;',
                                 exit_growth + '  on LowFull net_debit <= 30, growth <= 0;'))
    require(invoke(cli, 'trace', client) == expected, 'per-exit growth changed the trace')

    # Allowing even one cell to remain makes the two calls exceed the same cap.
    for cap in ('frames <= 6, growth <= 1;', 'frames <= 6;'):
        weakened = source.replace(PROVIDER_GROWTH, cap)
        provider.write_text(weakened)
        reject(cli, client, 'extra_cells: cannot prove')
        provider.write_text(weakened.replace('call contract ', 'call '))
        require(invoke(cli, 'trace', client) == expected, 'linked growth changed the trace')

    # A looser exit promise must leave the tighter general guarantee intact.
    provider.write_text(source.replace('on LowFull net_debit <= 30;',
                                       'on LowFull net_debit <= 30, growth <= 1;'))
    invoke(cli, 'check', client)
    provider.write_text(source.replace(PROVIDER_GROWTH, 'frames <= 6;')
                        .replace('prove { extra_cells <= 3*capacity + 8, growth <= 0; }', ''))
    before = invoke(cli, 'check', client)
    compare = next(line for line in before.splitlines() if line.startswith('own compareAudits('))
    require('extra_cells at_most 15*capacity + 40' in compare, compare)


def check_refusal(cli, path):
    def write(source):
        fixture(path, source, REFUSAL_BODY, steps=16, cells=5, frames=2)

    write(REFUSAL)
    checked = check_summary(cli, path, cells=4, frames=2)
    require('on Space.Full verified extra_cells <= 0, net_debit <= 5' in checked, checked)
    trace = invoke(cli, 'trace', path)
    lines = trace.splitlines()
    event, ledger = trace_event(lines, 'call recover(')
    require(fields(event) == dict(need=12, spent=12, returned=0, held=0), event)
    require(fields(ledger)['cells'] == 3 and fields(ledger)['during'] == 4, ledger)
    check_array(lines, 'drop a ', [19, 7], 2)
    total(lines, free=0, work=16)

    write(REFUSAL.replace('net_debit <= 5', 'net_debit <= 4'))
    reject(cli, path, 'net_debit: cannot prove')
    for clause in ('on Full extra_cells <= 0, net_debit <= 6;', 'on Full extra_cells <= 0;'):
        source = REFUSAL.replace(REFUSAL_DEBIT, clause)
        write(source)
        reject(cli, path, 'grant: cannot prove')
        write(source.replace('call contract ', 'call '))
        require(invoke(cli, 'trace', path) == trace, 'linked refund changed the trace')


def check_global_and_guarded(cli, path):
    fixture(path, GLOBAL_DEBIT)
    invoke(cli, 'check', path)
    fixture(path, GLOBAL_DEBIT.replace('net_debit <= 1', 'net_debit <= 0'))
    reject(cli, path, 'net_debit: cannot prove')

    for cap in ('frames <= 1, net_debit <= 2;', 'frames <= 1;',
                'frames <= 1; when size == 0 net_debit <= 1;'):
        fixture(path, GLOBAL_DEBIT.replace('frames <= 1, net_debit <= 1;', cap))
        reject(cli, path, 'grant: cannot prove')

    fixture(path, GUARDED)
    checked = invoke(cli, 'check', path)
    require('verified net_debit <= 2, growth <= 0' in checked, checked)
    fixture(path, GUARDED.replace('net_debit <= 2', 'net_debit <= 1'))
    reject(cli, path, 'net_debit: cannot prove')
    fixture(path, GUARDED.replace('size == 0 net_debit <= 2,', 'size == 1'))
    reject(cli, path, 'growth: cannot prove')

    for cap, diagnostic in (
            ('net_debit <= 2, net_debit <= 3', "duplicate 'net_debit'"),
            ('growth <= 0, growth <= 1', "duplicate 'growth'"),
            ('growth <= size*size', 'literal factor'),
            ('net_debit <= size*size*size', 'net_debit products require two affine factors')):
        fixture(path, GUARDED.replace('net_debit <= 2, growth <= 0', cap))
        reject(cli, path, diagnostic)
    fixture(path, GUARDED.replace('net_debit <= 2', 'net_debit <= size*size + 2'))
    invoke(cli, 'check', path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        check_scratch(cli, folder)
        path = folder / 'residuals.v'
        check_refusal(cli, path)
        check_global_and_guarded(cli, path)
    print('Published owning refund and growth checks passed.')


if __name__ == '__main__':
    main()
