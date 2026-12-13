"""Score all returned owners at each supplied command prefix, with both providers."""

import argparse
import json
from pathlib import Path
import tempfile

from harness import ROOT, dropped, fields, install, run, verify
from hidden.oracle import reference
from load import NAMES, program


def cases():
    pack = json.loads((ROOT / 'hidden/cases.json').read_text())
    rows = pack['cases']
    if pack['schema'] != 1 or len({c['id'] for c in rows}) != len(rows):
        raise ValueError('invalid case schema or duplicate names')
    for case in rows:
        if reference(case) != case['expected']:
            raise ValueError(case['id'])
    return rows


def ceiling(before, after):
    # Each operation can grow at most one allocation. The old slots coexist
    # with all replacement slots until copying completes.
    grew = [new for old, new in zip(before['capacities'], after['capacities'], strict=True)
            if new > old]
    if len(grew) > 1:
        raise ValueError('unexpected reference growth')
    return before['used_cells'] + sum(grew)


def measure(cli, folder, case, count, before, expected):
    (folder / 'trial.v').write_text(program(case, count))
    lines = run(cli, folder, 'trace', 'trial.v')
    outputs = [dropped(lines, name) for name in NAMES]
    arrays = [out[0] for out in outputs]
    capacities = [out[1] for out in outputs]
    ledger = outputs[-1][2]
    end = case['expected']['after_drop']
    cleaned = (ledger['held'] == ledger['slots'] == 0 and ledger['cells'] == end['used_cells']
               and case['pool_cells'] - ledger['cells'] == end['free_cells'])
    event, state = lines[-4].split(' | ')
    current = fields(state)
    used = current['cells']
    clear = current['held'] == current['slots'] == 0
    correct = arrays == expected['arrays']
    storage = (capacities == expected['capacities'] and used == expected['used_cells']
               and case['pool_cells'] - used == expected['free_cells'])
    if count == 0:
        if not (correct and storage and clear and cleaned):
            raise ValueError('loader disagrees with reference')
        return
    name = case['calls'][count-1]['name']
    if not event.startswith('call ' + name + '('):
        raise ValueError(event)
    cost = fields(event)
    peak = max(used, current.get('during', 0), fields(lines[-5].split(' | ')[1])['cells'])
    limit = ceiling(before, expected)
    row = dict(operation=name, contents=correct, storage=storage, settled=clear and cleaned,
               capacities=capacities, used=used, peak=peak, limit=limit, within_peak=peak <= limit,
               need=cost['need'], spent=cost['spent'], returned=cost['returned'], work=current['work'])
    if not correct:
        row['observed'] = arrays
    return row


CHECKS = ('contents', 'storage', 'settled', 'within_peak')


def evaluate(cli, provider, fixtures, client):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        install(folder, provider, client)
        try:
            summary = run(cli, folder, 'check', 'client.vlib')
        except ValueError as e:
            return dict(admitted=0, error=str(e))
        rows = []
        for case in fixtures:
            initial = case['expected']['initial']
            measure(cli, folder, case, 0, initial, initial)
            calls = []
            previous = initial
            for i, expected in enumerate(case['expected']['after_calls'], 1):
                try:
                    row = measure(cli, folder, case, i, previous, expected)
                except ValueError as e:
                    row = dict(operation=case['calls'][i-1]['name'], error=str(e))
                calls.append(row)
                previous = expected
            rows.append(dict(id=case['id'], calls=calls))
    counts = {k: sum(all(c.get(k, False) for c in r['calls']) for r in rows) for k in CHECKS}
    counts['all_observations'] = sum(all(c.get(k, False) for c in r['calls'] for k in CHECKS)
                                     for r in rows)
    counts['admitted'] = sum(all('error' not in c for c in r['calls']) for r in rows)
    contracts = [s for s in summary if s.startswith(('own stageBatch(', 'own finishBatch('))]
    return dict(counts, contracts=contracts, cases=rows)


def score(cli):
    for manifest in ('protocol.sha256', 'task.sha256', 'submission.sha256', 'scorer.sha256'):
        verify(manifest)
    fixtures = cases()
    return dict(count=len(fixtures), prefixes=sum(len(c['calls']) for c in fixtures),
                **{name: evaluate(cli, name, fixtures, ROOT / 'attempt')
                   for name in ('direct', 'tickets')})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    print(json.dumps(score(parser.parse_args().cli.resolve()), indent=2, sort_keys=True))
