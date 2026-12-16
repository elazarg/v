#!/usr/bin/env -S python3 -B
"""Check paired ticket guarantees with both booking providers."""

import argparse
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from loan import check_array, fixture, reject
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


CLIENT = LIBRARY / 'paired-booking.v'
BUNDLE = CLIENT.with_suffix('.vlib')
BOOKING = LIBRARY / 'booking.vlib'
ALTERNATE = ROOT / 'tests' / 'modules' / 'provider.vlib'
IMPORT = 'use "paired-booking.vlib";'
DATA = 'on Booked measure data >= records;'
INDEX = 'on Booked measure index >= offsets;'
FIRST = 'spare first >= input.data;'
SECOND = 'spare second >= input.index;'

ENVELOPE = '''
  linear Envelope {
    Sealed(Bundle);
    measure records = data;
    measure offsets = index;
  }

  own fn seal(Bundle) returns Envelope
  prove {
    grant <= 2, extra_cells <= 0, frames <= 1;
    measure records >= input.data;
    measure offsets >= input.index;
  } { wrap Envelope.Sealed; }

  own fn unseal(Envelope) returns Bundle
  prove {
    grant <= 2, extra_cells <= 0, frames <= 1;
    measure data >= input.records;
    measure index >= input.offsets;
  } { match { Sealed {} } }

  own fn reopen(Bundle) returns (array, array)
  prove {
    spare first >= input.data;
    spare second >= input.index;
  } {
    call contract seal();
    call contract unseal();
    call contract openPair();
  }
'''


def check_layouts(cli, path, source):
    # Include refusal of the first request, refusal of the second after
    # retaining the first allocation, exact fits and zero-width requests.
    require('index, 3, 2)' in source, source)
    for records, offsets, cells in product(range(4), range(4), range(2, 9)):
        path.write_text(source.replace('index, 3, 2)', f'index, {records}, {offsets})'))
        trace = invoke(cli, 'trace', path, '--cells', str(cells))
        lines = trace.splitlines()
        booked = records + offsets + 2 <= cells
        data_capacity = records if records + 2 <= cells else 0
        check_array(lines, 'drop data ', [7] * records if booked else [], data_capacity)
        check_array(lines, 'drop index ', [0] * offsets if booked else [], offsets if booked else 0)
        _, ledger = trace_event(lines, 'drop index ')
        require(fields(ledger)['held'] == fields(ledger)['cells'] == 0, ledger)


def check_guarantees(cli, path, library, source):
    for before, after, diagnostic in (
        (DATA, DATA.replace('records', 'offsets'), 'cannot prove measure data'),
        (INDEX, INDEX.replace('offsets', 'records'), 'cannot prove measure index'),
        (FIRST, FIRST.replace('input.data', 'input.index'), 'cannot prove spare lower bound'),
        (SECOND, SECOND.replace('input.index', 'input.data'), 'cannot prove spare lower bound'),
        (DATA, '', '(spare first >= records)'),
        (INDEX, '', '(spare second >= offsets)'),
        (FIRST, '', '(spare first >= records)'),
        (SECOND, '', '(spare second >= offsets)'),
    ):
        require(before in source, before)
        library.write_text(source.replace(before, after))
        reject(cli, path, diagnostic)
    library.write_text(source)


def check_nested(cli, path):
    fixture(path, IMPORT + ENVELOPE)
    summary = invoke(cli, 'check', path)
    for clause in ('measure records >= input.data', 'measure offsets >= input.index',
                   'measure data >= input.records', 'measure index >= input.offsets',
                   FIRST.removesuffix(';'), SECOND.removesuffix(';')):
        require(f'verified {clause}' in summary, summary)

    for original, changed, diagnostic in (
        ('measure offsets = index', 'measure offsets = data', 'duplicate measure projection'),
        ('measure records = data', 'measure records = width', "has no measure 'width'"),
        ('measure records = data', 'measure records = width first', 'measure path requires a pair'),
        ('input.records;', 'input.offsets;', 'cannot prove measure data'),
    ):
        fixture(path, IMPORT + ENVELOPE.replace(original, changed))
        reject(cli, path, diagnostic)


def check_access(cli, path):
    for declaration, diagnostic in (
        ('own fn mix(Ticket, Ticket) returns Bundle { wrap Bundle.Pair; }',
         "constructors of 'Bundle' are private to its defining module"),
        ('own fn separate(Bundle) returns (Ticket, Ticket) { match { Pair {} } }',
         "constructors of 'Bundle' are private to its defining module"),
        ('own fn inspect(Ticket) returns array { match { Run { cancel; } } }',
         "constructors of 'Ticket' are private to its defining module"),
        ('own fn orderDirectly(array) returns array { call order(1); }',
         "unknown ownership function 'order'"),
    ):
        fixture(path, IMPORT + '\n' + declaration)
        reject(cli, path, diagnostic)


def check_replacement(cli, reference, source):
    candidate = reference.with_name('candidate.vlib')
    first = '      focus dataTicket { call contract releaseTicket(); }\n'
    second = '      focus indexTicket { call contract releaseTicket(); }\n'
    require(first + second in source, 'openPair release sequence missing')
    reordered = source.replace(first + second, second + first)
    candidate.write_text(reordered)
    args = ('--against', reference, 'bookPair', 'openPair')
    summary = invoke(cli, 'check', candidate, *args)
    for name in ('bookPair', 'openPair'):
        require(f'verified {name} against reference contract' in summary, summary)

    candidate.write_text(reordered.replace(SECOND, ''))
    error = invoke(cli, 'check', candidate, *args, accept=False)
    require('different spare or measure guarantees' in error, error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    client_source, bundle_source = CLIENT.read_text(), BUNDLE.read_text()
    trace = invoke(cli, 'trace', CLIENT)
    require(trace == CLIENT.with_suffix('.out').read_text(), trace)
    summaries = []
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / CLIENT.name
        library = path.with_suffix('.vlib')
        provider = path.with_name(BOOKING.name)
        library.write_text(bundle_source)
        for implementation in (BOOKING, ALTERNATE):
            provider.write_text(implementation.read_text())
            path.write_text(client_source)
            checked = invoke(cli, 'check', path)
            summaries.append(checked)
            for text in ('linear Bundle (opaque)',
                         'on PairBooking.Booked verified measure data >= records',
                         'on PairBooking.Booked verified measure index >= offsets',
                         'on BatchRoom.Ready verified spare first >= records',
                         'on BatchRoom.Ready verified spare second >= offsets',
                         'uses contract bookPair', 'uses contract openPair'):
                require(text in checked, checked)
            check_layouts(cli, path, client_source)
            path.write_text(client_source)
            check_guarantees(cli, path, library, bundle_source)
            check_replacement(cli, library, bundle_source)

        require(summaries[0] == summaries[1], 'provider changed the client proof')
        provider.write_text(BOOKING.read_text())
        check_nested(cli, path)
        check_access(cli, path)
    print('Paired booking guarantees and 112 layouts passed for each ticket provider.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
