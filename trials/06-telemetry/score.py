"""Score one isolated stateful library. No decisions about data enter the V loader."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from load import program

ROOT = Path(__file__).resolve().parent
GRANT = {'openSession': 128, 'tick': 256, 'closeSession': 128}
LIMIT = 2**31


def verify(manifest):
    for line in (ROOT / manifest).read_text().splitlines():
        value, name = line.split('  ', 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != value:
            raise ValueError(f'{name} changed after sealing')


def oracle(data, args):
    """A reading is marked if either neighbor also qualifies, within the consumed prefix."""
    high = [0 <= threshold <= x for x, threshold in zip(data, args)]
    high += [False] * (len(data) + 1 - len(high))
    return [x + LIMIT if high[i] and (high[i-1] or high[i+1]) else x
            for i, x in enumerate(data)]


def fields(text):
    return {k: int(v) for k, v in re.findall(r'(\w+)=(\d+)', text)}


def run(cli, folder, mode, source):
    p = subprocess.run([cli, mode, source], cwd=folder, timeout=25,
                       text=True, capture_output=True)
    if p.returncode or p.stderr:
        raise ValueError((p.stderr or p.stdout).strip())
    return p.stdout.splitlines()


def measure(cli, folder, data, args, expected):
    (folder / 'trial.v').write_text(program(data, args))
    summary = run(cli, folder, 'check', 'trial.v')[-1]
    lines = run(cli, folder, 'trace', 'trial.v')
    first = next(i for i, line in enumerate(lines) if line.startswith('call '))
    base = fields(lines[first-1].split(' | ')[1])['cells']
    calls = lines[first:-2]
    names = ['openSession', *(['tick'] * len(args)), 'closeSession']
    need, spent = {}, {}
    peak = held = 0
    for name, line in zip(names, calls, strict=True):
        if not line.startswith(f'call {name}('):
            raise ValueError(line)
        event, state = map(fields, line.split(' | '))
        need[name] = max(need.get(name, 0), event['need'])
        spent[name] = max(spent.get(name, 0), event['spent'])
        peak = max(peak, max(state['cells'], state.get('during', 0)) - base)
        held = max(held, state['held'])
    closed = fields(calls[-1].split(' | ')[1])
    drop, ledger = lines[-2].split(' | ')
    output = json.loads(drop.split('words=')[1])
    settled = (closed['held'] == 0 and fields(ledger)['held'] == 0
               and fields(ledger)['cells'] == 0 and fields(ledger)['slots'] == 0)
    frames = fields(summary)['frames']
    within = (all(n <= GRANT[name] for name, n in need.items())
              and frames <= 8 and peak <= 16 and held <= 64)
    return dict(correct=output == expected, output=output, max_need=need, max_spent=spent,
                extra_cells=peak, held=held, frames=frames, cleaned=settled, within_limits=within)


def evaluate(cli, library, session, cases):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        shutil.copyfile(session, folder / 'session.vlib')
        shutil.copyfile(library, folder / 'tickets.vlib')
        try:
            summary = run(cli, folder, 'check', 'session.vlib')
        except ValueError as e:
            return {'admitted': 0, 'error': str(e)}
        outcomes = []
        for case in cases:
            try:
                row = measure(cli, folder, case['data'], case['args'], case['output'])
            except ValueError as e:
                row = {'error': str(e)}
            outcomes.append(dict(id=case['id'], **row))
    good = ('correct', 'cleaned', 'within_limits')
    counts = {k: sum(bool(r.get(k)) for r in outcomes) for k in good}
    counts['all_observations'] = sum(all(r.get(k) for k in good) for r in outcomes)
    counts['admitted'] = sum('error' not in r for r in outcomes)
    return dict(counts, contracts=[x for x in summary if x.startswith(('own ', 'linear Session'))],
                cases=outcomes)


def score(cli, library):
    for file in ('task.sha256', 'submission.sha256', 'protocol.sha256'):
        verify(file)
    expected = json.loads((ROOT / 'before.json').read_text())['inputs']['examples/library/tickets.vlib']
    if hashlib.sha256(library.read_bytes()).hexdigest() != expected:
        raise ValueError('tickets library changed')
    cases = json.loads((ROOT / 'hidden/cases.json').read_text())
    for case in cases:
        if oracle(case['data'], case['args']) != case['output']:
            raise ValueError(f"wrong fixture {case['id']}")
    result = dict(count=len(cases))
    for key, source in [('primary', 'session.vlib'), ('comparison', 'with-walk/session.vlib')]:
        file = ROOT / 'attempt' / source
        if file.exists():
            result[key] = evaluate(cli, library, file, cases)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    parser.add_argument('--library', type=Path, default=Path('examples/library/tickets.vlib'))
    args = parser.parse_args()
    print(json.dumps(score(args.cli.resolve(), args.library), indent=2, sort_keys=True))
