"""Independent oracle and development sweep. No cases here count toward the blind score."""
from pathlib import Path
import itertools
import json
import re
import shutil
import sys
import tempfile

from score import HERE, PROVIDERS, run, verify

MAX = 2**32 - 1


def cases():
    for n in range(65):
        # Tightest possible clipping, including runs interrupted by the median.
        yield list(range(n)), MAX
        # Zero requests have to be promoted to one on nonempty inputs.
        yield [MAX - i for i in range(n)], 0
        # Alternate tails, introduce duplicate bounds and test ties in the runs.
        values = (0, MAX, 12, 3, MAX-1, 12, 0, MAX, 12, 4, 12)
        yield [values[i % len(values)] for i in range(n)], 2
        # An interior rank and a deterministic sequence in arrival order.
        yield [((i+1)*2654435761 + n*214013) & MAX for i in range(n)], max(3, n//3)


def limits(n):
    return dict(steps=2*(77*n*n + 113*n + 8) + 96*n + 160,
                cells=2*n + 2*((n+1)//2) + 32, frames=8)


def rank(n, tail):
    return min(max(tail, 1), (n+1)//2)


def reference(values, tail):
    # Select by counts rather than sorting or invoking the provider.
    n = len(values)
    k = rank(n, tail)
    lo = max((x for x in values if sum(y < x for y in values) < k), default=0)
    hi = min((x for x in values if sum(y > x for y in values) < k), default=0)
    clipped = [max(lo, min(x, hi)) for x in values]
    changed = (x != y for x, y in zip(values, clipped))
    groups = (list(group) for key, group in itertools.groupby(enumerate(changed),
                                                              key=lambda p: p[1]) if key)
    best = max(groups, key=len, default=[])
    return dict(clipped=clipped, lower=lo, upper=hi,
                run_start=best[0][0] if best else n, run_length=len(best))


def selector_calls(row, n, tail):
    """Check direct calls in the trace. Ownership wrappers require separate inspection."""
    observed = []
    for call in row.get('calls', []):
        match = re.match(r'call (smallest|largest)\([^,]+, [^,]+, (\d+)\) -> ok reserved=(\d+) ', call)
        if match:
            observed.append((match[1], int(match[2]), int(match[3])))
        elif call.startswith(('call smallest(', 'call largest(')):
            return False
    target = [(op, rank(n, tail), 77*n*n + 113*n + 7) for op in ('largest', 'smallest')] if n else []
    return sorted(observed) == target


def audit(results):
    """Cross-check the original oracle, budgets and observed selector calls."""
    records = json.loads((HERE / 'hidden/cases.json').read_text())
    counts = {p: 0 for p in PROVIDERS}
    for case, response in zip(records, results['results'], strict=True):
        samples, tail = case['inputs']['samples'], case['inputs']['tail']
        if (case['id'] != response['id'] or reference(samples, tail) != case['outputs'] or
                any(case[k] != v for k, v in limits(len(samples)).items())):
            raise ValueError(f"fixture disagreement on {case['id']}")
        for provider in PROVIDERS:
            row = response.get(provider, {})
            counts[provider] += bool('calls' in row and selector_calls(row, len(samples), tail))
    return counts


def probe(cli, library):
    verify('task.sha256')
    verify('submission.sha256')
    check = audit(json.loads((HERE / 'results.json').read_text()))
    sys.path.insert(0, str(HERE / 'attempt'))
    from client import render
    summaries = {p: dict(passed=0, admitted=0, correct=0, direct_calls_ok=0,
                         peak_cells=0, peak_frames=0, max_work=0) for p in PROVIDERS}
    first = {}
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
        for values, tail in samples:
            n = len(values)
            expected = reference(values, tail)
            inputs = dict(samples=values, tail=tail)
            path.write_text(render(inputs))
            checks = []
            for provider in PROVIDERS:
                (folder / 'shortlist.vlib').write_text(api.replace('heap.vlib', provider + '.vlib'))
                row = run(cli, path, limits(n), expected)
                info = summaries[provider]
                info['admitted'] += row['admitted']
                info['correct'] += row.get('outputs') == expected
                if row.get('admitted'):
                    checks.append(row['preflight'])
                if 'calls' in row and selector_calls(row, n, tail):
                    info['direct_calls_ok'] += 1
                if not (row['within_limits'] and row.get('outputs') == expected and row.get('settled')):
                    first.setdefault(provider, dict(inputs=inputs, expected=expected, data=row))
                    continue
                work = int(re.search(r'work=(\d+)', row['total'])[1])
                cells, frames = map(int, re.search(r'cells=(\d+) slots=\d+ frames=(\d+)', row['preflight']).groups())
                info['passed'] += 1
                for key, actual in [('max_work', work), ('peak_cells', cells), ('peak_frames', frames)]:
                    info[key] = max(info[key], actual)
            same += len(checks) == 2 and checks[0] == checks[1]
    return dict(original_direct_calls_ok=check, samples=len(samples), providers=summaries,
                same_preflight=same, first_failure=first)


if __name__ == '__main__':
    print(json.dumps(probe(Path(sys.argv[1]).resolve(), Path('examples/library').resolve()),
                     sort_keys=True, indent=2))
