#!/usr/bin/env -S python3 -B
"""Audit one unchanged sample-log client across two providers and two controls."""

from duplex import array_drop, receipt
from library_cases import cli_path, client_path
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, invoke, require


DIRECT = LIBRARY / 'sample-log.vlib'
BUFFERED = LIBRARY / 'sample-log-buffered.vlib'
CLIENT = LIBRARY / 'sample-log-pair.v'
GRANT = 3 + 26
FREE_CELLS = 2 * 3 + 8
DRAW = 6 + GRANT + 2
CELLS = 4 + FREE_CELLS


def check_case(cli, client, provider, cells, call_work, peak, copies):
    minimum = 6 + call_work + 2
    args = (client, '--cells', str(cells))
    summary = invoke(cli, 'explore', *args, '--draw', str(DRAW))
    require(f'sufficient grant={GRANT} free_cells={FREE_CELLS} frames=2' in summary, summary)
    funding = invoke(cli, 'funding', *args)
    require(f'minimum-initial={minimum} limiting-transfer=8 gate=1' in funding, funding)

    # Check the proposed budget, the exact cutoff and one step below it.
    log = [41] + [52] * copies
    scratch = [] if copies == 4 else [9]
    for draw in (DRAW, minimum):
        lines = invoke(cli, 'trace', *args, '--draw', str(draw)).splitlines()
        receipt(lines, 'call submitSamples(', need=call_work, spent=call_work, returned=0,
                held=0, cells=4 + copies, peak=peak)
        array_drop(lines, 'log', log, 1 + copies)
        array_drop(lines, 'scratch', scratch, 1)
        _, cleanup = trace_event(lines, 'drop scratch ')
        require(fields(cleanup)['cells'] == fields(cleanup)['held'] == 0, cleanup)
        require(fields(lines[-1]) == dict(host=200 - draw, free=draw - minimum,
                                          work=minimum, burned=0), lines[-1])
    error = invoke(cli, 'trace', *args, '--draw', str(minimum - 1), accept=False)
    require('pool operation 8: need 1 free steps, only 0 guaranteed' in error, error)
    print(f'{provider:8} {cells:5} {call_work:5} {peak:5} {minimum:8}  {log}  {scratch}')
    return summary


def main():
    cli = cli_path(__doc__)
    with client_path('sample-log-buffered') as client:
        client.write_bytes(CLIENT.read_bytes())
        candidate = client.with_name(BUFFERED.name)
        compare = ('check', candidate, '--against', DIRECT, 'appendSamples')
        print(f'A grant of {GRANT}, {FREE_CELLS} free cells and 2 frames suffice for the call.')
        print(f'Use a draw of {DRAW} and compare {CELLS} cells with 9 cells.')
        print('provider cells  call  peak  minimum  log  scratch')
        candidate.write_bytes(DIRECT.read_bytes())
        invoke(cli, *compare)
        check_case(cli, client, 'direct', CELLS, call_work=18, peak=9, copies=4)
        check_case(cli, client, 'direct', 9, call_work=18, peak=9, copies=4)
        candidate.write_bytes(BUFFERED.read_bytes())
        invoke(cli, *compare)
        ample = check_case(cli, client, 'buffered', CELLS, call_work=22, peak=10, copies=4)
        check_case(cli, client, 'buffered', 9, call_work=25, peak=7, copies=1)
        print('Each minimum pays for both drops. One step less fails at drop scratch.')

        # Change one thing at a time in the buffered provider.
        explore = ('explore', client, '--cells', str(CELLS), '--draw', str(DRAW))
        original = BUFFERED.read_text()
        candidate.write_text(original.replace('progress with 1', 'progress with 2'))
        invoke(cli, 'check', candidate)
        error = invoke(cli, *compare, accept=False)
        require('cannot prove published progress with 1 free_cells from 2' in error, error)
        weak = invoke(cli, *explore)
        require(weak == ample.replace('free_cells=14', 'free_cells=15'), weak)
        print('Weaker progress passes this run but fails replacement.')

        candidate.write_text(original.replace('fill reading;', 'fill 0;'))
        invoke(cli, *compare)
        wrong = invoke(cli, *explore)
        require(wrong != ample and
                wrong == ample.replace('[41, 52, 52, 52, 52]', '[41, 0, 0, 0, 0]'), wrong)
        print('Writing zeros passes replacement but fails the expected log.')


if __name__ == '__main__':
    main()
