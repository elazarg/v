"""Check the sealed call pattern and probe single-resource deficits separately."""
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys
import tempfile

from score import HERE, PROVIDERS, verify


def check_calls(cases, scores):
    for case, result in zip(cases, scores['results'], strict=True):
        data = case['inputs']
        n = len(data['latencies'])
        k = min(n, data['target'])
        for provider in PROVIDERS:
            calls = result[provider]['calls']
            if not k and not calls:
                continue
            if (k and len(calls) == 2
                    and calls[0].startswith(f'call largest(selected, latencies, {k}) -> ok '
                                            f'reserved={77*n*n + 113*n + 7} ')
                    and calls[1].startswith('call latency_report(')):
                continue
            raise ValueError(f"{case['id']} {provider} unexpected calls {calls}")


def boundaries(cli, library):
    verify('task.sha256')
    verify('submission.sha256')
    cases = json.loads((HERE / 'hidden/cases.json').read_text())
    check_calls(cases, json.loads((HERE / 'results.json').read_text()))
    case = next(c for c in cases if c['id'] == 'long-all-selected')
    sys.path.insert(0, str(HERE / 'attempt'))
    from client import render
    original = render(case['inputs'])
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name in (*PROVIDERS, 'descent'):
            shutil.copyfile(library / f'{name}.vlib', folder / f'{name}.vlib')
        api = (library / 'shortlist.vlib').read_text()
        for provider in PROVIDERS:
            (folder / 'shortlist.vlib').write_text(api.replace('heap.vlib', provider + '.vlib'))
            for steps, cells, frames, diagnostic in (
                (325555, 231, 3, None),
                (325554, 231, 3, 'need 2773 free steps, only 2772 guaranteed'),
                (325555, 230, 3, 'could not reserve space'),
                (325555, 231, 2, 'dispatch needs 3 frames, capacity 2'),
            ):
                # Change only the pool header and matching draw.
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
