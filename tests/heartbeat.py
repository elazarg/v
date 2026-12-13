#!/usr/bin/env -S python3 -B
"""Check that the two heartbeat readers return with an atomic report and exact receipts."""

import argparse
from pathlib import Path
import shutil
import tempfile

from duplex import array_drop, receipt, reject
from shortlist import LIBRARY, ROOT, invoke, require


def capacity(words):
    return 1 << (len(words) - 1).bit_length() if words else 0


def fixture(path, north, south, initial, *, steps=512, frames=2):
    lines = [f'pool steps {steps} cells 40 slots 0 frames {frames} {{',
             '  use "heartbeat.vlib";',
             '  own fn collect(commit) returns (array, (array, array)) {',
             '    match { ok {} short { first {} } }',
             '  }', f'  draw {steps};']
    for name, words in (('north', north), ('south', south), ('report', initial)):
        lines.append(f'  array {name};')
        lines.extend(f'  push {name} {word};' for word in words)
    lines.extend(('  let result = call summarizeHeartbeats(report, (north, south), 10);',
                  '  let (report, (north, south)) = call collect(result);',
                  '  drop report;', '  drop north;', '  drop south;', '}'))
    path.write_text('\n'.join(lines) + '\n')


def check_example(cli):
    path = LIBRARY / 'heartbeat.v'
    checked = invoke(cli, 'check', path)
    require('peak cells=23 slots=0 frames=2' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call summarizeHeartbeats(', need=300, spent=300, returned=0,
            held=0, cells=19, peak=19)
    array_drop(lines, 'report', [55, 40, 15, 6, 2701], 8)
    array_drop(lines, 'north', [3, 14, 29, 40], 4)
    array_drop(lines, 'south', [10, 21, 55], 4)
    require(lines[-1] == 'total host=0 free=0 work=343 burned=0', lines[-1])


def check_cursor_cases(cli, path):
    north = [2, 13]
    south = [10, 25, 40, 43, 99]
    cases = (
        (north, south, [7, 8, 9, 10, 81, 82], [99, 43, 56, 6, 81, 82], 300, 291),
        (north, south, [7, 8, 9], [7, 8, 9], 5, 5),
        ([], [7, 15, 21], [0, 0, 0, 0], [21, 15, 6, 2], 134, 134),
        ([12, 14, 18, 22], [], [0, 0, 0, 0], [22, 14, 4, 4], 171, 171),
        ([], [], [0, 0, 0, 0], [10, 10, 0, 0], 23, 23),
        ([0, 1], [2], [0, 0, 0, 0], [10, 10, 0, 0], 140, 140),
        ([10, 10, 22, 4294967295], [18, 22, 4294967295], [0, 0, 0, 0],
         [4294967295, 22, 4294967273, 7], 300, 300),
    )
    # On short, the extra focus ticks once so the trace distinguishes the two tags.
    for left, right, initial, expected, need, spent in cases:
        fixture(path, left, right, initial)
        invoke(cli, 'check', path)
        lines = invoke(cli, 'trace', path).splitlines()
        occupied = 3 + capacity(left) + capacity(right) + capacity(initial)
        receipt(lines, 'call summarizeHeartbeats(', need=need, spent=spent,
                returned=need - spent, held=0, cells=occupied, peak=occupied)
        collect_cost = 2 if len(initial) >= 4 else 3
        receipt(lines, 'call collect(', need=collect_cost, spent=collect_cost,
                returned=0, held=0, cells=occupied, peak=occupied)
        array_drop(lines, 'report', expected, capacity(initial))
        array_drop(lines, 'north', left, capacity(left))
        array_drop(lines, 'south', right, capacity(right))

    # The seven timestamps can take six comparisons at entry. This merge
    # takes only three comparisons and returns nine credits after the call.
    fixture(path, north, south, [7, 8, 9, 10, 81, 82], steps=340)
    reject(cli, path, 'need 300 free steps, only 299 guaranteed')
    fixture(path, north, south, [7, 8, 9], frames=1)
    reject(cli, path, 'dispatch needs 2 frames, capacity 1')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_example(cli)
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        shutil.copy(LIBRARY / 'heartbeat.vlib', folder)
        check_cursor_cases(cli, folder / 'test.v')
    print('Heartbeat commit checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
