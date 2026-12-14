#!/usr/bin/env -S python3 -B
"""Check named measures across opaque ownership and contract calls."""

import argparse
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from loan import check_array, fixture, reject
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


ORDER_CLAIM = 'on Ready measure width >= width;'
RELEASE_CLAIM = 'spare >= input.width;'
PREPARE_CLAIM = 'on Reserved spare >= width;'

WRAPPERS = """
use "tickets.vlib";

own fn order(array, word width) returns Attempt
prove {
  grant <= capacity + width + 7, extra_cells <= 2*capacity + width, frames <= 2;
  on Ready measure width >= width;
} {
  call begin(width);
}

own fn releaseTicket(Ticket) returns array
prove {
  grant <= 3, extra_cells <= 0, frames <= 2;
  spare >= input.width;
} {
  call abort();
}
"""

PREPARE = """
use "wrappers.vlib";

exits Room { Reserved(array); Full(array); }

own fn prepare(array, word width) returns Room
prove {
  grant <= capacity + width + 14, extra_cells <= 2*capacity + width, frames <= 3;
  on Reserved spare >= width;
} {
  call order(width);
  match {
    Ready { call releaseTicket(); wrap Room.Reserved; }
    Refused { wrap Room.Full; }
  }
}
"""

INSTALL = """
use "prepare.vlib";

own fn install(array, word width, word value) returns array
prove { grant <= capacity + 2*width + 19, extra_cells <= 2*capacity + width, frames <= 4; } {
  call contract prepare(width);
  match {
    Reserved { reserve width; match { ready { fill value; } refused {} } }
    Full {}
  }
}
"""

LATER = """
use "prepare.vlib";

own fn later(Room, word width, word value) returns array {
  match {
    Reserved { reserve width; match { ready { fill value; } refused {} } }
    Full {}
  }
}
"""

RETRY = """
  array a;
  push a 9;
  let room = call prepare(a, 1);
  array ballast;
  let a = call later(room, 1, 8);
  drop a;
  drop ballast;
"""


def preparation(order, release):
    source = PREPARE
    for name, contract in (('order', order), ('releaseTicket', release)):
        if contract:
            source = source.replace(f'call {name}(', f'call contract {name}(')
    return source


def check_ticket_chain(cli, path):
    wrappers = path.with_name('wrappers.vlib')
    prepare = path.with_name('prepare.vlib')
    wrappers.write_text(WRAPPERS)
    body = 'array a; push a 9; let a = call install(a, 1, 8); drop a;'
    fixture(path, INSTALL, body, cells=4, frames=4)

    for order, release in product((False, True), repeat=2):
        prepare.write_text(preparation(order, release))
        checked = invoke(cli, 'check', path)
        require('on Room.Reserved verified spare >= width' in checked, checked)
        require('uses contract prepare' in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()
        check_array(lines, 'drop a ', [9, 8], 2)

    # Neither contract call can use a guarantee that the provider leaves implicit.
    prepare.write_text(preparation(True, True))
    for claim in (ORDER_CLAIM, RELEASE_CLAIM):
        wrappers.write_text(WRAPPERS.replace(claim, ''))
        reject(cli, path, 'cannot prove spare lower bound')

    wrappers.write_text(WRAPPERS.replace('call begin(width)', 'call begin(0)'))
    reject(cli, path, 'cannot prove')

    fixture(path, """
      use "tickets.vlib";
      own fn inspectTicket(Ticket) returns array { match { Run { cancel; } } }
    """)
    reject(cli, path, "constructors of 'Ticket' are private to its defining module")


def check_unproved_retry(cli, path):
    wrappers = path.with_name('wrappers.vlib')
    prepare = path.with_name('prepare.vlib')
    prepare.write_text(preparation(True, True).replace(PREPARE_CLAIM, ''))
    source = WRAPPERS.replace(ORDER_CLAIM, '').replace(RELEASE_CLAIM, '')
    fixture(path, LATER, RETRY, cells=4)
    summaries = []

    # Acquiring the requested slot before ballast arrives makes the retry fit.
    # Acquiring zero slots leaves only one free cell for a two-cell replacement.
    for request, words in (('width', [9, 8]), ('0', [9])):
        wrappers.write_text(source.replace('call begin(width)', f'call begin({request})'))
        checked = invoke(cli, 'check', path)
        summary = checked.split('own prepare(', 1)[1].split('own later(', 1)[0]
        summaries.append(summary)
        lines = invoke(cli, 'trace', path).splitlines()
        _, ledger = trace_event(lines, 'call later(')
        require('during=' not in ledger and fields(ledger)['held'] == 0, ledger)
        check_array(lines, 'drop a ', words, len(words))
    require(summaries[0] == summaries[1], '\n'.join(summaries))


def check_product_measure(cli, path):
    provider = path.with_name('allowance.vlib')
    source = (LIBRARY / provider.name).read_text()
    client = (LIBRARY / 'allowance.v').read_text()
    provider.write_text(source)
    path.write_text(client)
    checked = invoke(cli, 'check', path)
    require('uses contract prepareLog' in checked and 'uses contract openLog' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop log ', [41, 255, 255], 3)
    check_array(lines, 'drop sources ', [19], 1)

    # The measure follows the log through permutation. Neither sibling can claim it.
    for before, after in (('measure allowance = spare second', 'measure allowance = spare first'),
                          ('spare first >= input.allowance', 'spare second >= input.allowance')):
        updated = source.replace(before, after)
        require(updated != source, f'missing fixture text {before!r}')
        provider.write_text(updated)
        reject(cli, path, 'cannot prove')


def check_definitions(cli, path):
    for declaration, error in (
        ('linear X { Only(array); measure n = reserved; }', 'requires a pending reservation'),
        ('linear X { Only(pending); measure n = spare; }', 'requires an array'),
        ('linear X { Only(array); measure n = spare first; }', 'path requires a pair'),
        ('linear X { Only(array); measure n = value; }', 'unknown measure source'),
        ('linear X { Only(array); measure spare = spare; }', 'reserved for arrays'),
        ('linear X { Only(array); measure n = spare; measure n = spare; }', 'duplicate measure'),
        ('linear X { Only(array); measure a = spare; measure b = spare; }', 'duplicate measure projection'),
        ('linear X { One(array); Two(array); measure n = spare; }', 'single private constructor'),
        ('exits X { Only(array); measure n = spare; }', 'single private constructor'),
        ('own fn bad(array) returns array prove { measure width >= 0; } {}', "has no measure 'width'"),
        ('own fn bad(array) returns array prove { spare >= input.missing; } {}', "has no measure 'missing'"),
    ):
        fixture(path, declaration)
        reject(cli, path, error)


def check_transfer(cli, path):
    # The input amount and the first word parameter must never share a symbol.
    source = """
      linear Bundle { Wrap(array, array); measure quota = spare first; measure other = spare second; }
      own fn pack(array, array) returns Bundle
      prove {
        grant <= 2, extra_cells <= 0, frames <= 1;
        measure quota >= input.first.spare;
        measure other >= input.second.spare;
      } { wrap Bundle.Wrap; }
      own fn handoff(Bundle, word quota) returns Bundle
      prove {
        grant <= 1, extra_cells <= 0, frames <= 1;
        measure quota >= input.quota;
        measure other >= input.other;
      } {}
      own fn unpack(Bundle) returns (array, array)
      prove {
        grant <= 2, extra_cells <= 0, frames <= 1;
        spare first >= input.quota;
        spare second >= input.other;
      } { match { Wrap {} } }
      own fn relay(array, array) returns (array, array)
      prove { spare first >= input.first.spare; spare second >= input.second.spare; } {
        call contract pack(); call contract handoff(0); call contract unpack();
      }
    """
    fixture(path, source, 'array a; array b; let (a, b) = call relay(a, b); drop a; drop b;')
    summary = invoke(cli, 'check', path)
    require('verified measure quota >= input.quota' in summary and 'Bundle.Wrap' not in summary, summary)
    invoke(cli, 'trace', path)
    for change in ('input.other', 'quota'):
        fixture(path, source.replace('measure quota >= input.quota;', f'measure quota >= {change};'))
        reject(cli, path, 'cannot prove measure quota')
    fixture(path, source.replace('measure quota >= input.quota;', ''))
    reject(cli, path, 'cannot prove spare')


def check_refused_reservation(cli, path):
    source = """
      own fn request(array, word width) returns reservation
      prove {
        grant <= capacity + width + 3, extra_cells <= 2*capacity + width, frames <= 1;
        on refused spare >= input.spare;
      } { reserve width; }

      exits Attempt { Ready(array, array); Full(array, array); }
      own fn attempt(array, array, word width) returns Attempt
      prove { on Full spare first >= input.first.spare; } {
        first { call contract request(width); }
        match first {
          ready { first { cancel; } wrap Attempt.Ready; }
          refused { wrap Attempt.Full; }
        }
      }
    """
    fixture(path, source)
    summary = invoke(cli, 'check', path)
    require('on Attempt.Full verified spare first >= input.first.spare' in summary, summary)
    # Leave a single spare slot, then occupy the rest of the pool. On the
    # refusal path a smaller in-place request can use the original slot.
    client = """
      own fn prime(array) returns array {
        reserve 1; match { ready { cancel; } refused {} }
      }
      own fn retry(Attempt) returns (array, array) {
        match {
          Ready {}
          Full {
            first { reserve 1; match { ready { fill 44; } refused {} } }
          }
        }
      }
    """
    body = """
      array a; let a = call prime(a);
      array b;
      let result = call attempt(a, b, 2);
      let (a, b) = call retry(result);
      drop a; drop b;
    """
    fixture(path, source + client, body, cells=3)
    lines = invoke(cli, 'trace', path).splitlines()
    for op in ('attempt', 'retry'):
        event, ledger = trace_event(lines, f'call {op}(')
        require(fields(event)['spent'] > 0 and fields(ledger)['cells'] == 3, event)
    check_array(lines, 'drop a ', [44], 1)
    check_array(lines, 'drop b ', [], 0)

    # Refusal preserves the old allowance, regardless of what was requested.
    for before, after in (('>= input.spare', '>= width'),
                          ('input.first.spare', 'input.second.spare'),
                          ('on refused spare >= input.spare;', '')):
        fixture(path, source.replace(before, after))
        reject(cli, path, 'cannot prove spare')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with TemporaryDirectory() as temporary:
        path = Path(temporary) / 'measures.v'
        # The original library is also a sealed trial input. Extend its private
        # type only in the test kit, as a library author would.
        ticket = (LIBRARY / 'tickets.vlib').read_text()
        path.with_name('tickets.vlib').write_text(ticket.replace(
            'Run(pending);', 'Run(pending); measure width = reserved;'))
        check_ticket_chain(cli, path)
        check_unproved_retry(cli, path)
        check_product_measure(cli, path)
        check_definitions(cli, path)
        check_transfer(cli, path)
        check_refused_reservation(cli, path)
    print('Named measure checks passed.')


if __name__ == '__main__':
    main()
