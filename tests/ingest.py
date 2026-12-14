#!/usr/bin/env -S python3 -B
"""Compare fallible telemetry ingestion across array and ownership calls."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import shutil
import tempfile

from loan import check_array, reject, total
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


EXAMPLE = LIBRARY / 'ingest.v'
STEPS = 128


@dataclass(frozen=True)
class Attempt:
    status: str
    words: tuple[int, ...]
    capacity: int
    cells: int
    peak: int
    grant: int
    spent: int


@dataclass(frozen=True)
class Scenario:
    cells: int
    sample: int
    setup: str
    setup_work: int
    attempts: tuple[Attempt, ...]


FULL_LOG = '  push log 11;\n  push log 23;'
SPARE_LOG = FULL_LOG + '\n  pop log;'
REFUSED = Attempt('full', (11, 23), 2, 7, 7, 7, 3)
GROWN = Attempt('ok', (11, 23, 31), 4, 7, 9, 7, 7)
RETRY = Scenario(9, 31, FULL_LOG, 12, (REFUSED, GROWN))

# One guard tick, then two for a refusal or heartbeat. A nonzero
# sample pays for reserve, push and return, plus any copied words.
SCENARIOS = {
    'heartbeat': Scenario(5, 0, FULL_LOG, 9, (Attempt('ok', (11, 23), 2, 5, 5, 7, 3),)),
    'spare slot': Scenario(5, 31, SPARE_LOG, 10, (Attempt('ok', (11, 31), 2, 5, 5, 5, 5),)),
    'first allocation': Scenario(4, 31, '', 4, (Attempt('ok', (31,), 1, 4, 4, 5, 5),)),
    'retry after cleanup': RETRY,
    'still full after cleanup': Scenario(8, 31, FULL_LOG, 12, (
        REFUSED, Attempt('full', (11, 23), 2, 5, 5, 7, 3),
    )),
}


def fixture(declarations, scenario, mode):
    header = declarations.replace('cells 9', f'cells {scenario.cells}', 1)
    if mode != 'contract':
        header = header.replace('call contract tryReading', 'call tryReading')
    if mode in ('linked', 'contract'):
        call = f'let (log, pending) = call submitReading(log, pending, {scenario.sample});'
    else:
        call = f'call {mode}(log, {scenario.sample}) then {{ pop pending; }} else {{}};'
    setup = f'{scenario.setup}\n  array pending;\n  push pending 42;'
    actions = f'  {call}'
    if len(scenario.attempts) == 2:
        setup += '\n  array decode;\n  push decode 99;'
        actions += f'''
  if len(pending) == 1 {{
    read log 0;
    read pending 0;
    drop decode;
    {call}
  }} else {{ drop decode; }};'''
    return f'{header}\n  draw {STEPS};\n  array log;\n{setup}\n{actions}\n  drop pending;\n  drop log;\n}}\n'


def check_call(event, ledger, attempt, sample, mode):
    accepted = attempt.status == 'ok'
    grant, spent = attempt.grant, attempt.spent
    accounting = fields(event)
    if mode in ('linked', 'contract'):
        # Two owning dispatches, a focus, and the loan's dispatch and
        # operand precede the helper. Match once and acknowledge on
        # success with another focus, a three-step trim and its match.
        spent += 11 if accepted else 6
        need = max(5 + grant, spent)
        require(accounting == dict(need=need, spent=spent, returned=need - spent, held=0), event)
        charged = spent
    else:
        if mode == 'relayReading':
            # Initialize the local and invoke the child. Bind and return
            # its word on success or spend one tick propagating refusal.
            grant += 7
            spent += 7 if accepted else 5
        require(event.split(' -> ', 1)[1].split()[0] == attempt.status, event)
        require(accounting.get('result') == (sample if accepted else None), event)
        require(accounting.get('reserved') == grant and accounting.get('spent') == spent
                and accounting.get('returned') == grant - spent, event)
        require(array_words(event) == list(attempt.words) and accounting['capacity'] == attempt.capacity,
                event)
        charged = spent + 1  # Pool dispatch.
    state = fields(ledger)
    require(state['work'] == charged and state['held'] == 0, ledger)
    require(state['cells'] == attempt.cells and state.get('during', state['cells']) == attempt.peak,
            ledger)
    return charged


def check_receipts(lines, scenario, mode, *, example=False):
    function = 'submitReading' if mode in ('linked', 'contract') else mode
    calls = [line.split(' | ', 1) for line in lines if line.startswith(f'call {function}(')]
    require(len(calls) == len(scenario.attempts), calls)
    work = scenario.setup_work + 2  # Two final drops.
    for (event, ledger), attempt in zip(calls, scenario.attempts):
        work += check_call(event, ledger, attempt, scenario.sample, mode)
        if mode in ('appendReading', 'relayReading') and attempt.status == 'ok':
            work += 1  # Pop the acknowledged pending packet.

    if len(scenario.attempts) == 2:
        trace_event(lines, 'if 1 == 1 -> true')
        check_array(lines, 'drop decode ', [99], 1)
        _, released = trace_event(lines, 'drop decode ')
        require(fields(released)['cells'] == 5, released)
        work += 3  # Test the pending length and free the decode buffer.
        if not example:
            check_array(lines, 'read log 0 ', [11, 23], 2)
            check_array(lines, 'read pending 0 ', [42], 1)
            work += 2

    final = scenario.attempts[-1]
    check_array(lines, 'drop log ', final.words, final.capacity)
    check_array(lines, 'drop pending ', [] if final.status == 'ok' else [42], 1)
    _, closed = trace_event(lines, 'drop log ')
    require(fields(closed)['cells'] == 0 and fields(closed)['held'] == 0, closed)
    if example:
        event, ledger = trace_event(lines, 'call relayReading(log, 0) -> ok ')
        heartbeat = Attempt('ok', final.words, final.capacity, final.cells, final.cells, 5, 3)
        work += check_call(event, ledger, heartbeat, 0, 'relayReading')
    total(lines, free=STEPS - work, work=work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_receipts(invoke(cli, 'trace', EXAMPLE).splitlines(), RETRY, 'contract', example=True)
    declarations = EXAMPLE.read_text().split('  draw ', 1)[0].rstrip()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / 'client.v'
        shutil.copy(LIBRARY / 'ingest.vlib', path.parent)
        for name, scenario in SCENARIOS.items():
            traces = {}
            for mode in ('appendReading', 'relayReading', 'linked', 'contract'):
                path.write_text(fixture(declarations, scenario, mode))
                checked = invoke(cli, 'check', path)
                require(('uses contract tryReading' in checked) == (mode == 'contract'), checked)
                trace = invoke(cli, 'trace', path).splitlines()
                check_receipts(trace, scenario, mode)
                traces[mode] = trace
            require(traces['linked'] == traces['contract'], f'{name}: ownership traces differ')

        # The linked proof can use the provider's tighter inferred grant.
        # The same claim is too tight for the published contract.
        tight = fixture(declarations, RETRY, 'linked').replace(
            'returns (array, array) {',
            'returns (array, array)\n  prove { grant <= capacity + 16; } {',
            1,
        )
        path.write_text(tight)
        invoke(cli, 'check', path)
        path.write_text(tight.replace('call tryReading', 'call contract tryReading'))
        reject(cli, path, 'grant: cannot prove')
    print('Ingestion checks passed.')


if __name__ == '__main__':
    main()
