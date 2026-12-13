#!/usr/bin/env -S python3 -B
"""Check owned suffix trimming and reuse of the retained allocation."""

import argparse
from pathlib import Path
import tempfile

from loan import channel, check_array, check_summary, fixture, receipt, reject, total
from shortlist import LIBRARY, ROOT, invoke, require


PROVIDER = 'rollback.vlib'
IMPORT = f'use "{PROVIDER}";'
EXAMPLE = LIBRARY / 'rollback.v'
WORD_MAX = (1 << 32) - 1
TRIM = """
  own fn trimLog(array, word width) returns array
  prove { grant <= width + 4, extra_cells <= 0, frames <= 1; } {
    trim width;
    match { ok {} short {} }
  }
"""


def check_example(cli):
    checked = check_summary(cli, EXAMPLE, cells=7, frames=2)
    require('on Rollback.Removed verified spare >= width' in checked, checked)
    require('verified grant <= 2*width + 10, extra_cells <= 0, frames <= 2' in checked, checked)
    trace = invoke(cli, 'trace', EXAMPLE)
    require(trace == EXAMPLE.with_suffix('.out').read_text(), 'rollback trace changed')
    lines = trace.splitlines()
    check_array(lines, 'drop log ', [11, 23, 255, 255], 4)
    check_array(lines, 'drop ballast ', [], 0)


def check_trim(cli, path):
    samples = (11, WORD_MAX, 42, 45)
    for initialized, lengths, ballast, cells in (((), (0,), (), 1),
                                                  (samples, (0, 2, 4), ('a', 'b'), 7)):
        capacity = len(initialized)
        for length in lengths:
            for width in sorted({0, 1, length, length + 1, WORD_MAX}):
                # Fill the pool, including when the log has an uninitialized suffix.
                setup = channel('log', initialized, length) + [f'array {name};' for name in ballast]
                drops = ['drop log;', *(f'drop {name};' for name in ballast)]
                body = '\n'.join([*setup, f'let log = call trimLog(log, {width});', *drops])
                fixture(path, TRIM, body, cells=cells, frames=1)
                lines = invoke(cli, 'trace', path).splitlines()
                removed = width if width <= length else 0
                receipt(lines, 'trimLog', need=4 + removed, spent=4 + removed,
                        returned=0, cells=cells)
                check_array(lines, 'drop log ', initialized[:length - removed], capacity)


def check_limits(cli, path):
    # Give the call its exact grant and draw the final drop credit afterward.
    body = 'array log; push log 11; let log = call trimLog(log, 1); draw 1; drop log;'
    source = f'pool steps 9 cells 2 slots 0 frames 1 {{ {TRIM} draw 8; {body} }}'
    path.write_text(source)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'trimLog', need=5, spent=5, returned=0, cells=2)
    check_array(lines, 'drop log ', [], 1)
    total(lines, free=0, work=9)
    path.write_text(source.replace('draw 8;', 'draw 7;'))
    reject(cli, path, 'need 5 free steps, only 4 guaranteed')

    fixture(path, TRIM.replace('width + 4', 'width + 3'))
    reject(cli, path, 'grant: cannot prove')


def check_literals(cli, path):
    declaration = """
      exits Result { Removed(array); Short(array); }
      own fn discardPair(array) returns Result
      prove { grant <= 10, extra_cells <= 0; on Removed spare >= 2; } {
        trim 1;
        match {
          ok { trim 1; match { ok { wrap Result.Removed; } short { wrap Result.Short; } } }
          short { wrap Result.Short; }
        }
      }
      own fn revise(array) returns array
      prove { extra_cells <= 0; } {
        call discardPair();
        match { Removed { reserve 2; match { ready { fill 7; } refused {} } } Short {} }
      }
    """
    body = 'array log; push log 11; push log 23; let log = call revise(log); drop log;'
    fixture(path, declaration, body, cells=4, frames=2)
    check_array(invoke(cli, 'trace', path).splitlines(), 'drop log ', [7, 7], 2)


def check_public_spare(cli, path):
    provider = path.with_name(PROVIDER)
    original = provider.read_text()
    client = EXAMPLE.read_text()

    aliased = original.replace('trim width;', 'word count = width; trim count;')
    provider.write_text(aliased.replace('width + 5', 'width + 7'))
    path.write_text(client.replace('2*width + 10', '2*width + 12'))
    check_summary(cli, path, cells=7, frames=2)
    provider.write_text(original.replace('spare >= width', 'spare >= 0'))
    path.write_text(client.replace('grant <= 2*width + 10, ', ''))
    reject(cli, path, 'extra_cells: cannot prove')

    fixture(path, IMPORT)
    for claim in ('on Short spare >= width', 'on Removed spare >= 4294967295'):
        provider.write_text(original.replace('on Removed spare >= width', claim))
        reject(cli, path, 'cannot prove spare')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_example(cli)
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'trim.v'
        path.with_name(PROVIDER).write_text((LIBRARY / PROVIDER).read_text())
        check_trim(cli, path)
        check_limits(cli, path)
        check_literals(cli, path)
        check_public_spare(cli, path)
    print('Owned suffix trim checks passed.')


if __name__ == '__main__':
    main()
