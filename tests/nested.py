#!/usr/bin/env -S python3 -B
"""Check nested ownership calls through an affine stream contract."""

import argparse
import subprocess
from pathlib import Path
import shutil
import tempfile

from loan import check_array, check_summary, fixture, receipt, reject, total
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


IMPORTS = 'use "telemetry.vlib"; '
CONTRACT = """contract fn published(mut array a, array b, word limit, word weight)
    steps at_most 15*n+3 frames 2 append capped limit on full steps at_most 3 = record_samples;"""
WRAPPER = """own fn log(array, array) returns (array, array) {
    borrow published(1, 1);
    match { ok {} full {} }
}
"""


def check_public_refunds(cli, path):
    """Isolate the refund boundary using an affine grant and one reader."""
    interface = IMPORTS + CONTRACT
    client = '''array a; array b; push b 10;
      call published(a, b, 1, 1) then {} else {};
      drop a; drop b;'''
    # Both exits reserve the same body grant. Only refusal guarantees a refund.
    for cells, exit_name, upper, spent in ((3, 'full', 10, 3), (4, 'ok', 25, 9)):
        fixture(path, interface, client, steps=25, cells=cells)
        checked = check_summary(cli, path, cells, 2)
        require(f'pool work<={upper} ' in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()
        event, _ = trace_event(lines, 'call published(')
        require(f'-> {exit_name} reserved=18 spent={spent} returned={18 - spent}' in event, event)
        total(lines, free=18 - spent, work=7 + spent)
    fixture(path, interface, client, steps=24, cells=4)
    reject(cli, path, 'need 1 free steps, only 0 guaranteed')

    nested = 'array a; array b; push b 10; let (a, b) = call log(a, b); drop a; drop b;'
    declarations = IMPORTS + WRAPPER + CONTRACT
    for cells, limit, upper, need, spent in ((3, 26, 14, 22, 8), (4, 29, 29, 23, 14)):
        fixture(path, declarations, nested, steps=limit, cells=cells)
        checked = check_summary(cli, path, cells, 3)
        require(f'pool work<={upper} ' in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'log', need=need, spent=spent, returned=need - spent, cells=cells)
        total(lines, free=limit - 6 - spent, work=6 + spent)
    # Enough for the loan alone. The match inside log cannot spend the private saving.
    fixture(path, declarations, nested, steps=26, cells=4)
    reject(cli, path, 'need 23 free steps, only 22 guaranteed')
    # Nor may a subsequent pool command fund cleanup with that saving.
    fixture(path, declarations, nested, steps=28, cells=4)
    reject(cli, path, 'need 1 free steps, only 0 guaranteed')
    # A weaker contract changes the bound and frame admission, never the actual debit.
    for cap, upper, need in ((5, 16, 22), (30, 29, 23)):
        loose = declarations.replace('most 3 =', f'most {cap} =').replace('frames 2', 'frames 4')
        fixture(path, loose, nested, steps=29, cells=3, frames=5)
        checked = check_summary(cli, path, 3, 5)
        require(f'pool work<={upper} ' in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'log', need=need, spent=8, returned=need - 8, cells=3)
        total(lines, free=15, work=14)
        fixture(path, loose, nested, steps=29, cells=3, frames=4)
        reject(cli, path, 'dispatch needs 5 frames, capacity 4')


def check_paired(cli, path):
    # Paired calls must add both deferred refunds. With one spare cell
    # source order determines who gets to grow, even under split pricing.
    paired = """own fn twins((array, array), (array, array)) returns ((array, array), (array, array)) {
        %s { call log(); }
        %s { call log(); }
    }
    """
    body = """array a; array b; push b 10; array c; array d; push d 20;
        let ((a, b), (c, d)) = call twins((a, b), (c, d));
        drop a; drop b; drop c; drop d;"""
    for reverse in (False, True):
        blocks = paired % (('second', 'first') if reverse else ('first', 'second'))
        for cells, need, spent in ((6, 33, 19), (7, 48, 25), (8, 49, 31)):
            fixture(path, IMPORTS + WRAPPER + blocks + CONTRACT, body, steps=61, cells=cells, frames=4)
            lines = invoke(cli, 'trace', path).splitlines()
            receipt(lines, 'twins', need=need, spent=spent, returned=need - spent, cells=cells)
            for name, word, priority in (('a', 10, not reverse), ('c', 20, reverse)):
                success = cells == 8 or (cells == 7 and priority)
                check_array(lines, f'drop {name} ', [word] if success else [], int(success))
            total(lines, free=49 - spent, work=12 + spent)


def check_held(cli, path):
    # A deferred refund, a live named argument and a pending reservation
    # must all survive the same ownership transfer without mixing balances.
    policy = """own fn logAndReserve(array, array, word limit) returns (reservation, array) {
        borrow published(limit, 1);
        match { ok {} full {} }
        first { reserve 2; }
    }
    own fn releasePair(reservation, array) returns (array, array) {
        match first { ready { first { cancel; } } refused {} }
    }
    """
    body = """word limit = 1;
        array a; array b; push b 10;
        let (ticket, b) = call logAndReserve(a, b, word limit);
        let (a, b) = call releasePair(ticket, b);
        drop a; drop b; drop limit;"""
    fixture(path, IMPORTS + policy + CONTRACT, body, steps=40, cells=8)
    checked = check_summary(cli, path, 8, 3)
    require('pool work<=40 ' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, 'call logAndReserve(')
    require(fields(event) == dict(need=29, spent=17, returned=9, held=3, reads=1), event)
    state = fields(ledger)
    require(state['work'] == 18 and state['held'] == 3 and state['during'] == 8, ledger)
    receipt(lines, 'releasePair', need=3, spent=4, returned=2, cells=7)
    check_array(lines, 'drop a ', [10], 3)
    total(lines, free=9, work=31)
    fixture(path, IMPORTS + policy + CONTRACT, body, steps=39, cells=8)
    reject(cli, path, 'need 1 free steps, only 0 guaranteed')


def check_client(cli, path, cells, need, spent, upper, words):
    checked = invoke(cli, 'check', path)
    summary = (f'pool work<={upper} host=0 free>={107 - upper} burned=0 '
               f'peak cells={cells} slots=0 frames=4')
    require(summary in checked, checked)

    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, 'call recordBatch(')
    require(fields(event) == dict(need=need, spent=spent, returned=need - spent, held=0), event)
    state = fields(ledger)
    require(state['work'] == spent and state.get('during', state['cells']) == cells, ledger)
    for name, expected, capacity in (('log', words, len(words)), ('samples', [20, 30, 40], 4)):
        event, _ = trace_event(lines, f'drop {name} ')
        require(array_words(event) == expected and fields(event)['capacity'] == capacity, event)
    work = 17 + spent
    require(lines[-1] == f'total host=0 free={107 - work} work={work} burned=0', lines[-1])
    return checked


def check_providers(cli, folder):
    client = (LIBRARY / 'contract-log.v').read_text()
    contract = (LIBRARY / 'contract-log.vlib').read_text()
    provider = (LIBRARY / 'telemetry.vlib').read_text()
    slower = provider.replace('  for first in log {\n    set first = first + sample * weight;',
                              '  let contribution = sample * weight;\n'
                              '  for first in log {\n    set first = first + contribution;')
    # Both requested limits are positive. Removing the zero check saves
    # a tick even on refusal, which the next attempt cannot assume.
    faster = provider.replace('  if limit == 0 { return; }', '')
    require(provider != slower and provider != faster, 'telemetry fixture changed')
    interface = folder / 'contract-log.vlib'
    interface.write_text(contract)
    path = folder / 'contract-log.v'
    summaries = []
    for implementation, refusal, compact, primary in (
        (provider, 18, 53, 29), (faster, 16, 51, 28), (slower, 18, 57, 29),
    ):
        (folder / 'telemetry.vlib').write_text(implementation)
        public = []
        for cells, need, spent, upper, words in (
            (7, 88, refusal, 35, [10]),
            (9, 90, compact, 107, [80, 20]),
            (11, 82, primary, 99, [10, 20, 30, 40]),
        ):
            path.write_text(client.replace('cells 9', f'cells {cells}'))
            checked = check_client(cli, path, cells, need, spent, upper, words)
            public.append(tuple(line for line in checked.splitlines()
                                if line.startswith(('appendLog(', 'own ', '  ', 'pool '))))
        summaries.append(public)

        # A refusal must first reserve the full public grant. The retry
        # then needs those same credits plus the first attempt's debit.
        path.write_text(client.replace('107', '100'))
        reject(cli, path, 'need 88 free steps, only 87 guaranteed')
        # The successful retry's actual savings cannot fund the final drop.
        path.write_text(client.replace('107', '106'))
        reject(cli, path, 'need 1 free steps, only 0 guaranteed')
        path.write_text(client.replace('frames 4', 'frames 3'))
        reject(cli, path, 'dispatch needs 4 frames, capacity 3')

    require(summaries[0] == summaries[1] == summaries[2], 'preflight changed after switching providers')
    # The provider still spends three on refusal. A weaker guarantee alone
    # removes one credit from the retry even through the nested dispatch.
    interface.write_text(contract.replace('on full steps at_most 3', 'on full steps at_most 4')
                         .replace('18*capacity + 18', '18*capacity + 20'))
    path.write_text(client)
    reject(cli, path, 'need 1 free steps, only 0 guaranteed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        shutil.copy(LIBRARY / 'telemetry.vlib', folder)
        path = folder / 'nested.v'
        check_public_refunds(cli, path)
        check_paired(cli, path)
        check_held(cli, path)
        check_providers(cli, folder)
    print('Nested ownership contract checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
