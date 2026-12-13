#!/usr/bin/env -S python3 -B
"""Check the owned job preview's results and temporary storage."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from loan import check_array, check_summary, reject, total
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


JOBS = (19, 2, 8, 5)
STEPS = 2000


def fixture(path, *, cells, limit=8, jobs=JOBS, pops=0, frames=4, draw=STEPS, cleanup=0):
    path.write_text('\n'.join([
        f'pool steps {draw + cleanup} cells {cells} slots 0 frames {frames} {{',
        '  use "preview.vlib";',
        '  own fn releasePreview(Preview) returns (array, array) {',
        '    match { Ready {} Empty { first {} } Refused { first {} second {} } }',
        '  }',
        f'  draw {draw};',
        '  array jobs;',
        *(f'  push jobs {duration};' for duration in jobs),
        *(['  pop jobs;'] * pops),
        '  array report; push report 901;',
        f'  let attempt = call previewJobs(jobs, report, {limit});',
        *([f'  draw {cleanup};'] if cleanup else []),
        '  let (jobs, report) = call releasePreview(attempt);',
        '  drop report; drop jobs;',
        '}\n',
    ]))


def check_preview(cli, path, *, peak, frames, need, spent, release, times, jobs=JOBS, pops=0,
                  budget=STEPS):
    checked = check_summary(cli, path, cells=peak, frames=frames)
    for tag in ('Ready', 'Empty', 'Refused'):
        row = next(line for line in checked.splitlines() if line.startswith(f'  on Preview.{tag} '))
        require(row.endswith('growth at_most 0') == (tag != 'Ready'), row)
    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, 'call previewJobs(')
    require(fields(event) == dict(need=need, spent=spent, returned=need - spent, held=0), event)
    state = fields(ledger)
    require(state['work'] == spent and state['held'] == 0 and state['cells'] == 7 + len(times)
            and state.get('during', state['cells']) == peak, ledger)
    # Empty focus blocks give each release arm a distinct cost without changing its payload.
    event, _ = trace_event(lines, 'call releasePreview(')
    require(fields(event)['spent'] == release, event)
    check_array(lines, 'drop jobs ', jobs[:len(jobs) - pops], 4)
    check_array(lines, 'drop report ', (901, *times), 1 + len(times))
    work = 14 + pops + spent + release + 2
    total(lines, free=budget - work, work=work)


def check_paths(cli, path):
    # The four initialized words and report identifier occupy seven cells.
    # The shortlist adds three cells. Growing the report adds three more at peak.
    for cells, peak, frames, need, spent, release, times in (
        (7, 7, 1, 10, 10, 4, ()),           # No room for an empty shortlist.
        (8, 8, 4, 1704, 21, 4, ()),         # The header fits, but the shortlist does not.
        (12, 10, 4, 1757, 238, 4, ()),      # The old report overlaps the new allocation.
        (13, 13, 4, 1762, 249, 2, (2, 7)),
    ):
        fixture(path, cells=cells)
        check_preview(cli, path, peak=peak, frames=frames, need=need, spent=spent,
                      release=release, times=times)

    for limit, pops in ((0, 0), (8, 3), (8, 4)):
        # An empty selection spends nine steps, uses one frame and needs no free cells.
        draw = 14 + pops + 9
        # A zero cap rules out positive local counts even before the length
        # is read. A positive cap still permits both branches at admission.
        ceiling = 1 if limit == 0 else 4
        fixture(path, cells=7, limit=limit, pops=pops, frames=ceiling, draw=draw, cleanup=5)
        check_preview(cli, path, peak=7, frames=1, need=9, spent=9, release=3, times=(),
                      pops=pops, budget=draw + 5)
        fixture(path, cells=7, limit=limit, pops=pops, frames=ceiling, draw=draw - 1, cleanup=5)
        reject(cli, path, 'need 9 free steps, only 8 guaranteed')

    for limit, pops, need, spent in ((1, 0, 1743, 184), (8, 1, 1091, 149)):
        fixture(path, cells=11, limit=limit, pops=pops)
        check_preview(cli, path, peak=11, frames=4, need=need, spent=spent, release=2, times=(2,),
                      pops=pops)

    jobs = (4294967295, 4294967294, 4294967294, 4294967295)
    fixture(path, cells=13, jobs=jobs)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop jobs ', jobs, 4)
    check_array(lines, 'drop report ', (901, 4294967294, 4294967295), 3)


def check_gates(cli, path):
    draw = 14 + 1762
    fixture(path, cells=13, draw=draw, cleanup=4)
    check_preview(cli, path, peak=13, frames=4, need=1762, spent=249, release=2, times=(2, 7),
                  budget=draw + 4)
    fixture(path, cells=13, draw=draw - 1, cleanup=4)
    reject(cli, path, 'need 1762 free steps, only 1761 guaranteed')
    fixture(path, cells=13, frames=3)
    reject(cli, path, 'dispatch needs 4 frames, capacity 3')


def check_rejections(cli, path):
    for body, error in (
        ('word count = len(first);', "cannot project 'first' from 'array'"),
        ('word count = len(self);', 'local count needs a word bound'),
        ('if limit == 0 {} else { start; }', "expected 'array', found 'opening'"),
        ('if limit == 0 { word local = 1; } else {} reserve local;', "unknown word 'local'"),
        ('scratch { first { start; } } else {}', "expected '(array, array)', found '(opening, array)'"),
    ):
        path.write_text('pool steps 0 cells 0 slots 0 frames 0 {\n'
                        f'  own fn invalid(array, word limit) returns array {{ {body} }}\n'
                        '}\n')
        reject(cli, path, error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for name in ('preview.vlib', 'shortlist.vlib', 'heap.vlib', 'descent.vlib'):
            shutil.copyfile(LIBRARY / name, folder / name)
        path = folder / 'preview.v'
        check_paths(cli, path)
        check_gates(cli, path)
        check_rejections(cli, path)
    print('Owned job preview checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
