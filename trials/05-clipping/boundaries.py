"""Recheck all pool receipts and shrink one budget at a time on a maximum-size case."""
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys
import tempfile

from score import HERE, PROVIDERS, verify
from probe import audit, rank


def check_records():
    cases = json.loads((HERE / 'hidden/cases.json').read_text())
    results = json.loads((HERE / 'results.json').read_text())
    counts = audit(results)
    if any(x != len(cases) for x in counts.values()):
        raise ValueError('incorrect selector calls')
    for case, result in zip(cases, results['results'], strict=True):
        n = len(case['inputs']['samples'])
        r = rank(n, case['inputs']['tail'])
        # Each power-of-two resize pays for copying the previous allocation.
        pushes = n + sum(cap + 1 for cap in range(n) if cap == 0 or cap & (cap - 1) == 0)
        work = 2*(77*n*n + 113*n + 8) + pushes + 42*n + 6*r + 101 if n else 85
        for provider in PROVIDERS:
            row = result[provider]
            if (not row['pass'] or not result['same_preflight']
                    or not row['preflight'].startswith(f'pool work<={work} ')):
                raise ValueError((case['id'], provider, row))
    return next(c['inputs'] for c in cases if c['id'] == 'max_size_rank_capped')


def boundaries(cli, library):
    verify('submission.sha256')
    verify('task.sha256')
    inputs = check_records()
    sys.path.insert(0, str(HERE / 'attempt'))
    from client import render
    original = render(inputs)
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name in (*PROVIDERS, 'descent'):
            shutil.copyfile(library / f'{name}.vlib', folder / f'{name}.vlib')
        api = (library / 'shortlist.vlib').read_text()
        for provider in PROVIDERS:
            (folder / 'shortlist.vlib').write_text(api.replace('heap.vlib', provider + '.vlib'))
            for steps, cells, frames, diagnostic in (
                (648379, 101, 3, None),
                (648378, 101, 3, 'need 1 free steps, only 0 guaranteed'),
                (648379, 100, 3, 'need 101 cells, capacity 100'),
                (648379, 101, 2, 'dispatch needs 3 frames, capacity 2'),
            ):
                source = re.sub(r'^pool .*?\{', f'pool steps {steps} cells {cells} slots 0 frames {frames} {{',
                                original, count=1)
                source = re.sub(r'draw \d+;', f'draw {steps};', source, count=1)
                (folder / 'trial.v').write_text(source)
                for action in ('check', 'trace'):
                    proc = subprocess.run([cli, action, 'trial.v'], cwd=folder, text=True,
                                          capture_output=True, timeout=20)
                    if diagnostic:
                        if not proc.returncode or diagnostic not in proc.stderr or proc.stdout:
                            raise ValueError((provider, action, diagnostic, proc.stderr))
                    elif proc.returncode or proc.stderr:
                        raise ValueError((provider, action, proc.stderr))
                    if action == 'check':
                        final = (proc.stderr or proc.stdout).splitlines()[-1]
                        key = f'{steps} steps, {cells} cells, {frames} frames'
                        if results.setdefault(key, final) != final:
                            raise ValueError('provider-dependent boundary')
    return results


if __name__ == '__main__':
    print(json.dumps(boundaries(Path(sys.argv[1]).resolve(), Path('examples/library').resolve()),
                     sort_keys=True, indent=2))
