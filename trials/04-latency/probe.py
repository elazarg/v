"""Development checks separate from the sealed evaluation. See REPORT.md."""

from pathlib import Path
import json
import re
import shutil
import sys
import tempfile

from score import HERE, PROVIDERS, run, verify

MAX = 2**32 - 1


def cases():
    for n in range(65):
        # Every rank requested, maximal output, and repeated insertions at the front.
        yield list(range(n)), MAX, 0
    for n in (1, 2, 3, 7, 8, 15, 16, 31, 32, 63, 64):
        yield [MAX] * n, 1, MAX
        yield [0] * n, MAX, 1
        yield [(5 * i + 1) % 7 for i in range(n)], n // 2, 4
        yield [MAX - i for i in range(n)], 0, 1


def reference(values, target, minimum):
    # Rank by counting values strictly above each candidate, without sorting.
    if not values or target == 0:
        return dict(cutoff=0, flagged_indices=[])
    selected = min(x for x in values if sum(y > x for y in values) < target)
    cutoff = max(selected, minimum)
    return dict(cutoff=cutoff, flagged_indices=[i for i, x in enumerate(values) if x >= cutoff])


def probe(cli, library):
    verify('submission.sha256')
    sys.path.insert(0, str(HERE / 'attempt'))
    from client import render
    summary = {p: dict(passed=0, worst_work=0, peak_cells=0, peak_frames=0) for p in PROVIDERS}
    failures = []
    same = 0
    samples = list(cases())
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for lib in (HERE / 'attempt').glob('*.vlib'):
            shutil.copyfile(lib, folder / lib.name)
        for name in (*PROVIDERS, 'descent'):
            shutil.copyfile(library / f'{name}.vlib', folder / f'{name}.vlib')
        api = (library / 'shortlist.vlib').read_text()
        path = folder / 'trial.v'
        for i, (values, target, minimum) in enumerate(samples):
            n = len(values)
            limits = dict(steps=77*n*n + 625*n + 1031, cells=6*n + 32, frames=16)
            expected = reference(values, target, minimum)
            path.write_text(render(dict(latencies=values, target=target, minimum=minimum)))
            checks = []
            for provider in PROVIDERS:
                (folder / 'shortlist.vlib').write_text(api.replace('heap.vlib', provider + '.vlib'))
                row = run(cli, path, limits, expected)
                if (not row['within_limits'] or row.get('outputs') != expected or not row.get('settled')):
                    failures.append(dict(case=i, provider=provider, data=row))
                    continue
                checks.append(row['preflight'])
                work = int(re.search(r'work=(\d+)', row['total'])[1])
                cells, frames = map(int, re.search(r'cells=(\d+) slots=\d+ frames=(\d+)', checks[-1]).groups())
                info = summary[provider]
                info['passed'] += 1
                for key, actual in [('worst_work', work), ('peak_cells', cells), ('peak_frames', frames)]:
                    info[key] = max(info[key], actual)
            same += len(checks) == 2 and checks[0] == checks[1]
    return dict(samples=len(samples), providers=summary, same_preflight=same,
                failed_runs=len(failures), first_failure=next(iter(failures), None))


if __name__ == '__main__':
    print(json.dumps(probe(Path(sys.argv[1]).resolve(), Path('examples/library').resolve()),
                     sort_keys=True, indent=2))
