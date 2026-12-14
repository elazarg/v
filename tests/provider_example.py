#!/usr/bin/env -S python3 -B
"""Replay a portable sample log against both conforming providers."""

import argparse
from pathlib import Path
import shutil
import tempfile

from duplex import array_drop, receipt, reject
from saved_words import check_progress_promise, check_requirement, owner_summary
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


EXAMPLE = LIBRARY / 'sample-log.v'
DIRECT = EXAMPLE.with_suffix('.vlib')
BUFFERED = LIBRARY / 'sample-log-buffered.vlib'
WORD_MAX = (1 << 32) - 1

# Pool cells, copies appended, grant needed, work spent, peak pool cells.
CASES = {
    DIRECT: ((2, 0, 15, 11, 2), (3, 0, 15, 11, 2), (5, 1, 15, 13, 4),
             (13, 10, 19, 19, 13), (14, 10, 19, 19, 13)),
    BUFFERED: ((3, 0, 19, 15, 3), (5, 1, 19, 17, 4),
               (13, 1, 19, 17, 4), (14, 10, 23, 23, 14)),
}


def check_run(cli, path, source, case, *, first=41, count=10, sample=52):
    cells, copies, need, spent, peak = case
    source = source.replace('cells 5 slots', f'cells {cells} slots')
    source = source.replace('push log 41;', f'push log {first};')
    source = source.replace('log, 10, 52', f'log, {count}, {sample}')
    path.write_text(source)

    trace = invoke(cli, 'trace', path)
    lines = trace.splitlines()
    capacity = 1 + copies
    receipt(lines, 'call logBatch(', need=need, spent=spent, returned=need - spent,
            held=0, cells=capacity + 1, peak=peak)
    receipt(lines, 'call closeBatch(', need=2, spent=2, returned=0, held=0,
            cells=capacity + 1, peak=capacity + 1)
    array_drop(lines, 'log', [first] + [sample] * copies, capacity)
    _, cleanup = trace_event(lines, 'drop log ')
    require(fields(cleanup)['cells'] == fields(cleanup)['held'] == 0, cleanup)
    require(fields(lines[-1]) == dict(host=0, free=23 - spent, work=6 + spent, burned=0),
            lines[-1])
    return trace


def check_pair(cli, path):
    """Preserve the independent client's whole sweep, including the rejected case."""
    source = (LIBRARY / 'sample-log-pair.v').read_text()
    summaries = []
    for provider, offset, work in ((DIRECT, 0, (23, 25, 26)), (BUFFERED, 1, (31, 33, 30))):
        path.write_text(source.replace(BUFFERED.name, provider.name))
        summaries.append(owner_summary(invoke(cli, 'check', path), 'submitSamples'))
        for cells in range(4, 13):
            args = ('trace', path, '--cells', str(cells))
            if cells == 4 and provider == BUFFERED:
                require('save requires one free cell' in invoke(cli, *args, accept=False), args)
                continue
            lines = invoke(cli, *args).splitlines()
            outcome = 2 if cells >= 9 + offset else 1 if cells >= 6 + offset else 0
            copies = (0, 1, 4)[outcome]
            array_drop(lines, 'log', [41] + [52] * copies, 1 + copies)
            array_drop(lines, 'scratch', [] if outcome == 2 else [9], 1)
            _, cleanup = trace_event(lines, 'drop scratch ')
            require(fields(cleanup)['cells'] == fields(cleanup)['held'] == 0, cleanup)
            require(fields(lines[-1])['work'] == work[outcome], lines[-1])
    require(summaries[0] == summaries[1], summaries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    replacement = invoke(cli, 'check', BUFFERED, '--against', DIRECT, 'appendSamples')
    require('verified appendSamples' in replacement and 'progress with 1 free_cells' in replacement,
            replacement)

    source = EXAMPLE.read_text()
    caller_summaries = []
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / EXAMPLE.name
        for provider, cases in CASES.items():
            shutil.copyfile(provider, path.with_name(provider.name))
            client = source.replace(DIRECT.name, provider.name)
            path.write_text(client)
            checked = invoke(cli, 'check', path)
            check_requirement(checked, 'appendSamples', int(provider == BUFFERED))
            check_progress_promise(checked, 'appendSamples', 1)
            check_progress_promise(checked, 'logBatch', 1)
            caller = owner_summary(checked, 'logBatch')
            require('  uses contract appendSamples' in caller, caller)
            caller_summaries.append(caller)

            for case in cases:
                trace = check_run(cli, path, client, case)
                if provider == DIRECT and case[0] == 5:
                    require(trace == EXAMPLE.with_suffix('.out').read_text(), trace)

            # Preserve a zero already in the log and append the maximum word.
            wide = (7, 3, 12, 12, 6) if provider == DIRECT else (7, 3, 16, 16, 7)
            check_run(cli, path, client, wide, first=0, count=3, sample=WORD_MAX)

        insufficient = source.replace(DIRECT.name, BUFFERED.name).replace('cells 5 slots', 'cells 2 slots')
        path.write_text(insufficient)
        reject(cli, path, 'save requires one free cell')
        check_pair(cli, path)

    require(caller_summaries[0] == caller_summaries[1], caller_summaries)
    print('Sample log providers share a contract and pass the retry and cleanup checks.')


if __name__ == '__main__':
    main()
