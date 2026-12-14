"""Replay the scalar queue client and compare its costs with the compact client."""
import json
from pathlib import Path
import sys

from audit import audit
from development import replace
from score import CASES, ROOT, evaluate, fields


def aggregate(report):
    rows = report['rows'].values()
    calls = [call for row in rows for call in row['calls']]
    bounds = [fields(row['bound']) for row in rows]
    grant, footprint = report['summary'][0].split(' grant at_most ')[1].split(' extra_cells at_most ')
    extra_cells, frames = footprint.rsplit(' frames ', 1)
    return dict(
        grant_bound=grant, extra_cells_bound=extra_cells, frame_bound=int(frames),
        grants=sum(call['need'] for call in calls),
        process_work=sum(call['spent'] for call in calls),
        pool_work=sum(row['work'] for row in rows),
        peak_cells=max(row['peak'] for row in rows),
        bounded_peak_cells=max(bound['cells'] for bound in bounds),
        bounded_pool_frames=max(bound['frames'] for bound in bounds),
        opening_credit=sum(row['credit'] for row in report['funding'].values()),
    )


def compare(report, compact, provider):
    assert report['passed'] == compact['passed'] == len(CASES), provider
    assert report['prefixes'] == compact['prefixes'] == sum(len(case['calls']) for case in CASES), provider
    assert report['rows'].keys() == compact['rows'].keys(), provider
    assert report['funding'].keys() == compact['funding'].keys(), provider
    for name, row in report['rows'].items():
        old = compact['rows'][name]
        context = (provider, name)
        # Both replays compare every prefix's exits, arrays and capacities to the same oracle.
        assert row['correct'] and old['correct'] and row['exits'] == old['exits'], context
        assert not row['prefix_failures'] and not old['prefix_failures'], context
        assert row['peak'] == old['peak'] and row['work'] <= old['work'], context
        bounds, old_bounds = fields(row['bound']), fields(old['bound'])
        assert all(bounds[key] == old_bounds[key] for key in ('cells', 'frames')), context
        for call, old_call in zip(row['calls'], old['calls'], strict=True):
            assert all(call[key] == old_call[key] for key in ('free_cells', 'extra')), context
            assert all(call[key] <= old_call[key] for key in ('need', 'spent')), context
        funding, old_funding = report['funding'][name], compact['funding'][name]
        assert all(funding[key] <= old_funding[key] for key in ('credit', 'work')), context

    before, after = aggregate(compact), aggregate(report)
    assert all(before[key] == after[key] for key in ('extra_cells_bound', 'frame_bound')), provider
    savings = {key: before[key] - after[key]
               for key in ('grants', 'process_work', 'pool_work', 'opening_credit')}
    assert all(value > 0 for value in savings.values()), (provider, savings)
    return dict(compact=before, scalar=after, savings=savings)


def main(cli):
    baseline = json.loads((ROOT / 'development/compact.json').read_text())
    client = ROOT / 'development/scalar.vlib'
    results = {}
    reports = {}
    for provider in 'AB':
        compact = baseline[provider]
        assert replace(cli, ROOT / provider / 'gate.vlib') == compact['comparison'], provider
        report = evaluate(cli, client, provider, CASES)
        assert report.get('interface') and report.get('proof'), (provider, report.get('check_error'))
        report['funding'] = audit(cli, client, provider)
        results[provider] = dict(
            schedules=report['passed'], prefixes=report['prefixes'],
            funding_boundaries=len(report['funding']), **compare(report, compact, provider),
        )
        reports[provider] = report
    assert reports['A']['summary'] == reports['B']['summary']
    assert all(row['credit'] == reports['B']['funding'][name]['credit']
               for name, row in reports['A']['funding'].items())
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
