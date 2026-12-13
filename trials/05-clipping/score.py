"""Replay the sealed client against both providers and score its observable trace."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROVIDERS = ('heap', 'selection')
sys.dont_write_bytecode = True


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(manifest):
    for row in (HERE / manifest).read_text().splitlines():
        expected, name = row.split('  ', 1)
        if digest(HERE / name) != expected:
            raise ValueError(f'manifest mismatch for {name}')


def output_at_drop(lines, name):
    prefix = f'drop {name} '
    hits = [line.split(' | ', 1)[0] for line in lines if line.startswith(prefix)]
    if len(hits) != 1:
        return {'drops': len(hits)}
    match = re.search(r' (?:value|words)=(\d+|\[[\d, ]*\])$', hits[0])
    if not match:
        return {'unreadable': hits[0]}
    return json.loads(match[1])


def run(cli, path, limits, names):
    source = path.read_text()
    row = {'admitted': False, 'correct': False, 'within_limits': False}
    header = re.search(r'\bpool\s+steps\s+(\d+)\s+cells\s+(\d+)\s+slots\s+(\d+)\s+frames\s+(\d+)', source)
    if not header:
        raise ValueError('missing pool declaration')
    row['budget'] = dict(zip(('steps', 'cells', 'slots', 'frames'), map(int, header.groups())))
    row['within_limits'] = all(row['budget'][k] <= n for k, n in limits.items())
    for action in ('check', 'trace'):
        proc = subprocess.run([cli, action, path.name], cwd=path.parent,
                              capture_output=True, text=True, timeout=20)
        if proc.returncode or proc.stderr:
            row['error'] = (proc.stderr or proc.stdout).strip()
            row['stage'] = action
            return row
        lines = proc.stdout.splitlines()
        if action == 'check':
            row['preflight'], = [line for line in lines if line.startswith('pool ')]
            row['admitted'] = True
    row['outputs'] = {key: output_at_drop(lines, key) for key in names}
    row['total'] = lines[-1]
    row['calls'] = [line.split(' | ', 1)[0].split(' length=', 1)[0]
                    for line in lines if line.startswith('call ')]
    row['settled'] = bool(re.search(r'\bcells=0 (?:during=\d+ )?slots=0\b', lines[-2])
                          and 'held=0 ' in lines[-2])
    return row


def score(cli, lib):
    verify('task.sha256')
    verify('submission.sha256')
    cases = json.loads((HERE / 'hidden/cases.json').read_text())
    sealed = json.loads((HERE / 'before.json').read_text())
    for name in ('shortlist', 'descent', *PROVIDERS):
        file = f'{name}.vlib'
        if digest(lib / file) != sealed['inputs']['examples/library/' + file]:
            raise ValueError(f'{file} has changed since the freeze')
    sys.path.insert(0, str(HERE / 'attempt'))
    from client import render
    results = []
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        for source in (HERE / 'attempt').glob('*.vlib'):
            if (lib / source.name).exists():
                raise ValueError(f'shadowing library {source.name}')
            shutil.copyfile(source, folder / source.name)
        for name in (*PROVIDERS, 'descent'):
            shutil.copyfile(lib / f'{name}.vlib', folder / f'{name}.vlib')
        interface = (lib / 'shortlist.vlib').read_text()
        path = folder / 'trial.v'
        for case in cases:
            result = {'id': case['id']}
            results.append(result)
            limits = {k: case[k] for k in ('steps', 'cells', 'frames')}
            try:
                path.write_text(render(case['inputs']))
                result['program_sha256'] = digest(path)
            except Exception as exc:
                result['error'] = str(exc)
                continue
            for provider in PROVIDERS:
                (folder / 'shortlist.vlib').write_text(interface.replace('heap.vlib', provider + '.vlib'))
                row = run(cli, path, limits, case['outputs'])
                row['correct'] = row.get('outputs') == case['outputs']
                row['pass'] = row['correct'] and row['within_limits'] and row.get('settled', False)
                result[provider] = row
            a, b = (result[p] for p in PROVIDERS)
            result['same_preflight'] = 'preflight' in a and a['preflight'] == b.get('preflight')
    verify('submission.sha256')
    verify('task.sha256')
    counts = {name: {k: sum(r.get(name, {}).get(k, False) for r in results)
                     for k in ('admitted', 'correct', 'within_limits', 'pass')}
              for name in PROVIDERS}
    return {'cases': len(cases), 'counts': counts,
            'same_preflight': sum(r.get('same_preflight', False) for r in results),
            'results': results}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    parser.add_argument('--library', type=Path, default=Path('examples/library'))
    args = parser.parse_args()
    print(json.dumps(score(args.cli.resolve(), args.library.resolve()), indent=2, sort_keys=True))
