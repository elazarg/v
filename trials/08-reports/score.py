"""Score the sealed client and oracle with the supplied V executable."""
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CLI = Path(sys.argv[1]).resolve()
PROVIDERS = ('direct', 'copy')


def program(case):
    setup = []
    for owner in ('history', 'audit'):
        setup.append(f'array {owner};')
        setup.extend(f'push {owner} {x};' for x in case['initial'][owner])
    words = ', '.join(str(case['words'][key]) for key in ('sample', 'received', 'dropped'))
    return f"""pool steps 100000 cells {case['pool_cells']} slots 0 frames 64 {{
  use "client.vlib";
  draw 100000;
  {' '.join(setup)}
  let (history, audit) = call recordReport(history, audit, {words});
  drop history;
  drop audit;
}}
"""


def run(path, command):
    out = subprocess.run([CLI, command, 'driver.v'], cwd=path, capture_output=True,
                         text=True, timeout=15)
    if out.returncode:
        raise ValueError(out.stderr.strip().replace(str(path), '<trial>'))
    return out.stdout.splitlines()


def numbers(line):
    return {k: int(n) for k, n in re.findall(r'(\w+)=(\d+)', line)}


def check(root, case):
    (root / 'driver.v').write_text(program(case))
    summary = run(root, 'check')
    lines = run(root, 'trace')
    caller = next(line for line in summary if line.startswith('own recordReport('))
    index = next(i for i, line in enumerate(lines) if line.startswith('call recordReport('))
    event, ledger = lines[index].split(' | ')
    bill = numbers(event)
    before, after = numbers(lines[index-1]), numbers(ledger)
    setup = before['cells'] + case['free_cells_after_setup'] == case['pool_cells']
    observed = {}
    for owner in ('history', 'audit'):
        line = next(line for line in lines if line.startswith(f'drop {owner} '))
        observed[owner] = dict(contents=json.loads(re.search(r'words=(\[.*?\])', line)[1]),
                               capacity=numbers(line)['capacity'])
    closed = numbers(lines[-2])
    accounting = (bill['need'] == bill['spent'] + bill['returned']
                  and after['work'] == bill['spent'] == before['free'] - after['free']
                  and closed['cells'] == closed['held'] == closed['slots'] == 0
                  and after.get('during', after['cells']) <= case['pool_cells'])
    return dict(accepted=True, layout=observed == case['expected'], setup=setup,
                accounting=accounting, bill=bill, observed=observed, caller=caller,
                pool=summary[-1], peak=after.get('during', after['cells']))


def main():
    cases = json.loads((ROOT / 'hidden/cases.json').read_text())['cases']
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        shutil.copyfile(ROOT / 'attempt/client.vlib', path / 'client.vlib')
        for case in cases:
            row = results[case['name']] = {}
            for provider in PROVIDERS:
                shutil.copyfile(ROOT / f'tool/{provider}.vlib', path / 'reading.vlib')
                try:
                    row[provider] = check(path, case)
                except ValueError as error:
                    row[provider] = dict(accepted=False, diagnostic=str(error))
            a, b = (row[p] for p in PROVIDERS)
            if a['accepted'] and b['accepted']:
                row['same_summary'] = a['caller'] == b['caller']
                # Provider copy adds a single two-step local initialization
                # on every invocation, including heartbeats and refusals.
                row['expected_calls'] = b['bill']['spent'] - a['bill']['spent'] == 2 * len(case['trace'])
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
