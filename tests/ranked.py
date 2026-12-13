#!/usr/bin/env -S python3 -B
"""Check nested shortlist calls through a quadratic resource contract."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from loan import check_array, check_summary, receipt, reject, total
from selection_baseline import fields, trace_event
from shortlist import GRANT, LIBRARY, PROVIDERS, ROOT, invoke, require


STEPS = 1719
FRAMES = 5
SETUP = 12
CLEANUP = 4


def check_client(cli, path, source, provider_work):
    compact, primary = provider_work
    public = []
    # The longest list needs four spare cells. The compact list needs two.
    for cells, need, debit, spent, words in (
        (7, GRANT + 10, 15, 15, []),
        (8, GRANT + 12, GRANT + 12, compact + 12, [2, 4]),
        (10, GRANT + 6, GRANT + 6, primary + 6, [8, 7, 4, 2]),
    ):
        path.write_text(source.replace('cells 8 ', f'cells {cells} '))
        checked = check_summary(cli, path, cells, FRAMES)
        require('verified grant <=' in checked, checked)
        upper = SETUP + debit + CLEANUP
        require(f'pool work<={upper} host=0 free>={STEPS - upper} ' in checked, checked)
        public.append(tuple(line for line in checked.splitlines() if line.startswith(
            ('exits RankedJobs', 'smallest(', 'largest(', 'own ', '  ', 'pool '))))

        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'rankJobs', need=need, spent=spent, returned=need - spent,
                cells=6 + len(words))
        check_array(lines, 'drop report ', words, len(words))
        check_array(lines, 'drop jobs ', [8, 2, 7, 4], 4)
        work = SETUP + spent + CLEANUP
        total(lines, free=STEPS - work, work=work)
    return public


def check_refused_destination(cli, path, source):
    # Both the destination and reader contribute to the entry length. With
    # no spare cells, neither refusal may change the populated destination.
    size = 5
    need = 77 * size * size + 113 * size + 7 + 10
    steps = SETUP + 2 + need
    path.write_text(source.replace(str(STEPS), str(steps)).replace('cells 8 ', 'cells 7 ')
                    .replace('  array report;', '  array report;\n  push report 10;'))
    checked = check_summary(cli, path, cells=7, frames=FRAMES)
    work = SETUP + 2 + 15 + CLEANUP
    require(f'pool work<={work} host=0 free>={steps - work} ' in checked, checked)

    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'rankJobs', need=need, spent=15, returned=need - 15, cells=7)
    check_array(lines, 'drop report ', [10], 1)
    check_array(lines, 'drop jobs ', [8, 2, 7, 4], 4)
    total(lines, free=steps - work, work=work)


def check_limits(cli, path, source, ranked, interface, shortlist):
    # A short budget can block the retry or the final cleanup. Savings from
    # the successful selector do not count as guaranteed credit.
    for steps, expected in (
        (1712, 'need 1701 free steps, only 1700 guaranteed'),
        (1718, 'need 1 free steps, only 0 guaranteed'),
    ):
        path.write_text(source.replace(str(STEPS), str(steps)))
        reject(cli, path, expected)
    path.write_text(source.replace('frames 5', 'frames 4'))
    reject(cli, path, 'dispatch needs 5 frames, capacity 4')

    path.write_text(source)
    ranked_source = ranked.read_text()
    ranked.write_text(ranked_source.replace('77*capacity', '76*capacity'))
    reject(cli, path, 'grant: cannot prove')

    # A weaker public refusal guarantee costs one credit on the retry,
    # even though the provider still spends three steps on refusal.
    ranked.write_text(ranked_source.replace('+ 19', '+ 20'))
    interface.write_text(shortlist.replace('at_most 3 = nlargest;', 'at_most 4 = nlargest;'))
    reject(cli, path, 'need 1 free steps, only 0 guaranteed')
    ranked.write_text(ranked_source)


def check_forecast(cli, folder, success_work):
    """Price the selector after both capacity-dependent and word-dependent growth."""
    library = folder / 'forecast.vlib'
    original = (LIBRARY / library.name).read_text()
    library.write_text(original)
    path = folder / 'forecast.v'
    source = (LIBRARY / path.name).read_text()
    for cells, peak, frames, upper, need, spent, jobs, report in (
        (7, 4, 1, 17, 8, 6, [8, 2], []),
        (8, 8, 4, 28, 1703, 17, [8, 2, 6, 6], []),
        (9, 9, 4, 1716, 1705, success_work, [8, 2, 6, 6], [8, 6, 6]),
    ):
        path.write_text(source.replace('cells 9', f'cells {cells}'))
        checked = check_summary(cli, path, peak, frames)
        require(f'pool work<={upper} ' in checked and '154*capacity*count' in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()
        event, ledger = trace_event(lines, 'call forecast(')
        require(fields(event) == dict(need=need, spent=spent, returned=need - spent, held=0), event)
        state = fields(ledger)
        require(state.get('during', state['cells']) == peak, ledger)
        check_array(lines, 'drop jobs ', jobs, len(jobs))
        check_array(lines, 'drop report ', report, len(report))
        total(lines, free=1716 - spent - 11, work=spent + 11)

    # The original factored cap remains valid. The two growth policies
    # now stay distinct, so their mixed coefficient falls from 308 to 154.
    clauses = """prove {
      grant <= 77*(2*capacity + count)*(2*capacity + count) + 227*capacity + 114*count + 17;
      when count == 2 grant <= 308*capacity*capacity + 843*capacity + 553;
    }"""
    annotated = original.replace('returns Forecast {', 'returns Forecast ' + clauses + ' {')
    library.write_text(annotated)
    checked = invoke(cli, 'check', path)
    require(checked.count('verified grant <=') == 2, checked)
    require(invoke(cli, 'trace', path).splitlines() == lines, 'annotations changed forecast')
    tightened = annotated.replace('77*(2*capacity + count)*(2*capacity + count)',
                                  '308*capacity*capacity + 154*count*capacity + 77*count*count')
    tightened = tightened.replace('843*capacity', '422*capacity')
    library.write_text(tightened)
    checked = invoke(cli, 'check', path)
    require(checked.count('verified grant <=') == 2, checked)
    require(invoke(cli, 'trace', path).splitlines() == lines, 'tighter caps changed forecast')
    library.write_text(tightened.replace('154*count*capacity', '153*count*capacity'))
    reject(cli, path, 'all inputs: grant: cannot prove')
    library.write_text(tightened.replace('422*capacity', '421*capacity'))
    reject(cli, path, 'when count == 2: grant: cannot prove')
    library.write_text(original)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    source = (LIBRARY / 'ranked.v').read_text()
    contract = (LIBRARY / 'shortlist.vlib').read_text()
    summaries = []

    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for name in (*PROVIDERS, 'descent.vlib', 'ranked.vlib'):
            shutil.copyfile(LIBRARY / name, folder / name)
        path = folder / 'ranked.v'
        ranked = folder / 'ranked.vlib'
        interface = folder / 'shortlist.vlib'
        for provider, work, forecast in zip(PROVIDERS, ((178, 267), (148, 169)), (229, 181)):
            shortlist = contract.replace('"heap.vlib"', f'"{provider}"')
            interface.write_text(shortlist)
            summaries.append(check_client(cli, path, source, work))
            check_refused_destination(cli, path, source)
            check_forecast(cli, folder, forecast)
            check_limits(cli, path, source, ranked, interface, shortlist)

    require(summaries[0] == summaries[1], 'public preflight changed after switching providers')
    print('Quadratic shortlist ownership checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
