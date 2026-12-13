"""Recheck every frozen prefix and isolate work spent from up-front funding."""

import argparse
import json
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from score import cases, evaluate, reference, verify


def scaling():
    for size in (17, 1025):
        # Both initial lengths leave room for the entire suffix in place.
        # Changing the prefix cannot change the provider's copy cost.
        for name, actual in [('clear', None), ('cleanup', 0), ('one', 1), ('five', 5)]:
            calls = []
            if actual is not None:
                calls.append(dict(name='stageBatch', args=[2147483646, 2, 2]))
            calls.append(dict(name='finishBatch', args=[4096 if actual is None else actual]))
            case = dict(id=f'{name}_{size}', pool_cells=10000,
                        initial=[[99] * size, [19, 20]], calls=calls)
            case['expected'] = reference(case)
            yield case


def cycles():
    rng = Random(417)
    for i in range(72):
        initial = [[rng.randrange(4294967295) for _ in range(rng.randrange(6))] for _ in range(2)]
        calls = []
        for _ in range(2):
            target = rng.randrange(19)
            first = rng.choice([0, 2147483647, rng.randrange(2147483648)])
            calls.append(dict(name='stageBatch', args=[first, target, rng.randrange(target + 1)]))
            calls.append(dict(name='finishBatch', args=[rng.randrange(18)]))
        # Both headers are allocated before any push. During a resize the
        # previous slots and the new slots must fit simultaneously.
        live = peak = 2
        for words in initial:
            capacity = 0
            while capacity < len(words):
                new = max(1, 2 * capacity)
                peak = max(peak, live + new)
                live += new - capacity
                capacity = new
        case = dict(id=str(i), initial=initial, calls=calls, pool_cells=peak + rng.randrange(21))
        case['expected'] = reference(case)
        yield case


def replay(cli, stress=False):
    for file in ('task.sha256', 'protocol.sha256', 'scorer.sha256', 'submission.sha256'):
        verify(file)
    report = {}
    for name in ('direct', 'tickets'):
        frozen = cases()
        extra = list(scaling())
        trial = evaluate(cli, name, frozen, HERE)
        probe = evaluate(cli, name, extra, HERE)
        if (trial.get('all_observations') != len(frozen)
                or probe.get('all_observations') != len(extra)):
            raise ValueError((name, trial, probe))
        rows = {c['id']: c['calls'][-1] for c in probe['cases']}
        for label in ('clear', 'cleanup', 'one', 'five'):
            small, large = (rows[f'{label}_{n}'] for n in (17, 1025))
            if small['spent'] != large['spent']:
                raise ValueError((label, small, large))
        report[name] = dict(frozen=trial, scaling=rows)
        if stress:
            samples = list(cycles())
            run = evaluate(cli, name, samples, HERE)
            if run.get('all_observations') != len(samples):
                raise ValueError((name, run))
            report[name]['two_cycle_passes'] = len(samples)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    parser.add_argument('--stress', action='store_true', help='add 72 seeded two-cycle scenarios')
    args = parser.parse_args()
    print(json.dumps(replay(args.cli.resolve(), args.stress), indent=2, sort_keys=True))
