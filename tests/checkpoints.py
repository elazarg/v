#!/usr/bin/env -S python3 -B
"""Exercise proof cuts through joins, failed obligations and credit gates."""

from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

from loan import fixture, reject
from shortlist import LIBRARY, ROOT, invoke, require


CHECK = 'checkpoint spare first >= records;'
BUDGET = 'grant <= 4*capacity + 3*records + 2*offsets + 50, extra_cells <= 8*capacity + 3*records + offsets, frames <= 4;'


def paired(cli, path):
    for library in ('paired-booking.vlib', 'booking.vlib'):
        shutil.copyfile(LIBRARY / library, path.with_name(library))
    code = (LIBRARY / 'paired-booking.v').read_text()
    require(CHECK in code and BUDGET in code, code)
    path.write_text(code)
    summary = invoke(cli, 'check', path)
    require('3*records + 2*offsets + 43 extra_cells at_most 8*capacity + 3*records + offsets frames 4' in summary, summary)
    receipts = [invoke(cli, 'trace', path, '--cells', str(c)) for c in range(2, 9)]
    funding = invoke(cli, 'funding', path)
    require('minimum-initial=49' in funding, funding)
    # Changing the proof grouping may tighten the grant. It must not add a
    # frame or change either refusal, the retained capacities or work.
    named = 'owners (data, index); checkpoint spare data >= records;'
    for hint in ('checkpoint;', CHECK + ' checkpoint;', named, ''):
        path.write_text(code.replace(CHECK, hint).replace(BUDGET, '' if not hint else BUDGET))
        require(invoke(cli, 'funding', path) == funding, hint)
        invoke(cli, 'trace', path, '--draw', '49')
        invoke(cli, 'trace', path, '--draw', '48', accept=False)
        for c, expected in enumerate(receipts, 2):
            require(invoke(cli, 'trace', path, '--cells', str(c)) == expected, (hint, c))

    for old, new, why in (
        (CHECK, named.replace('spare data', 'spare index'), 'checkpoint: cannot prove'),
        (CHECK, 'checkpoint spare first >= offsets;', 'checkpoint: cannot prove'),
        (CHECK, 'checkpoint spare second >= offsets;', 'checkpoint: cannot prove'),
        (CHECK, 'checkpoint spare first >= input.first.spare;', 'checkpoint needs a word'),
        (CHECK, 'checkpoint spare first >= unknown;', 'checkpoint:'),
        ('on Ready spare first >= records;', '', 'checkpoint: cannot prove'),
        ('+ 50, extra_cells', '+ 42, extra_cells', 'cannot prove'),
        ('frames <= 4;', 'frames <= 3;', 'frames'),
    ):
        require(old in code, old)
        path.write_text(code.replace(old, new))
        reject(cli, path, why)

    # The Booked arm can also cut while the payload is still opaque.
    marker = 'Booked { call contract openPair();'
    code = code.replace(marker, 'Booked { checkpoint measure data >= records; call contract openPair();')
    require(marker not in code and 'checkpoint measure data' in code, code)
    path.write_text(code)
    require(invoke(cli, 'trace', path) == receipts[5], code)
    path.write_text(code.replace('measure data >= records', 'measure index >= records'))
    reject(cli, path, 'checkpoint: cannot prove measure index')


def branching(cli, path):
    # The branches stop at different intermediate types. A reservation
    # remains live at the first cut and the refused arm never acquires one.
    program = """
      own fn edit(array, word mode) returns array {
        if mode {
          reserve 2;
          match {
            ready { checkpoint; cancel; checkpoint spare >= 2; }
            refused { checkpoint; }
          }
        } else {
          checkpoint;
          save 8;
          take x;
          reserve 1;
          match { ready { fill x; } refused {} }
        }
      }
    """
    plain = program.replace('checkpoint spare >= 2;', '').replace('checkpoint;', '')
    for cells in (2, 3):
        for mode in (0, 1):
            body = f'array data; let data = call edit(data, {mode}); drop data;'
            fixture(path, plain, body, cells=cells, frames=1)
            original = invoke(cli, 'trace', path)
            fixture(path, program, body, cells=cells, frames=1)
            require(invoke(cli, 'trace', path) == original, (mode, cells))
    fixture(path, program.replace('spare >= 2', 'spare >= 3'))
    reject(cli, path, 'checkpoint: cannot prove')
    fixture(path, program.replace('refused { checkpoint;', 'refused { checkpoint spare >= 2;'))
    reject(cli, path, 'checkpoint: cannot prove')


if __name__ == '__main__':
    cli = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v'
    with TemporaryDirectory() as folder:
        path = Path(folder) / 'proof.v'
        paired(cli, path)
        branching(cli, path)
    print('Checked proof cuts across owner and word branches.')
