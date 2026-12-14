"""Replay frozen or development clients. Only the submitted V code runs the policy."""
from itertools import takewhile
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'task'))
from oracle import solve

TAGS = json.loads((ROOT / 'task/tags.json').read_text())
CASES = json.loads((ROOT / 'task/hidden.json').read_text())
STEPS = 10000000
ARRAYS = ('firstBuf', 'secondBuf', 'thirdBuf')


def run(cli, mode, path):
    p = subprocess.run([cli, mode, path.name], cwd=path.parent, text=True,
                       capture_output=True, timeout=30)
    if p.returncode != 0:
        return None, p.stderr.strip().replace(str(path.parent), '<kit>')
    if p.stderr:
        raise ValueError(p.stderr)
    return p.stdout.splitlines(), None


def fields(row):
    return {k: int(v) for k, v in re.findall(r'(\w+)=(\d+)', row)}


def program(case, draw=STEPS):
    # Capacity setup and exit observation take place outside process.
    # Keep every observation live until final cleanup, including on prefixes.
    observer = '\n'.join(f'      {tag} {{ second {{ commit({i}); match {{ ok {{}} short {{}} }} }} }}'
                         for i, tag in enumerate(TAGS))
    cells = sum(case['capacities']) + 3 + 2*len(case['calls'])
    limit = cells + case['free']
    prefix = f'''pool steps {STEPS} cells {limit} slots 0 frames 6 {{
  use "client.vlib";
  own fn kitCapacity(array, word count) returns array {{
    reserve count;
    match {{ ready {{ cancel; }} refused {{}} }}
  }}
  own fn kitObserve(Decision, array) returns (((array, array), array), array) {{
    match first {{
{observer}
    }}
  }}
  draw {draw};'''
    lines = [prefix]
    for name, values, cap in zip(ARRAYS, case['arrays'], case['capacities'], strict=True):
        assert len(values) <= cap
        lines += [f'  array {name};', f'  let {name} = call kitCapacity({name}, {cap});']
        lines.extend(f'  push {name} {v};' for v in values)
    for i in range(len(case['calls'])):
        lines.append(f'  array mark{i}; push mark{i} 99;')
    for i, (x, y) in enumerate(case['calls']):
        lines += [f'  let decision = call process((firstBuf, secondBuf), thirdBuf, {x}, {y});',
                  f'  let (((firstBuf, secondBuf), thirdBuf), mark{i}) = call kitObserve(decision, mark{i});']
    lines.extend(f'  drop {name};' for name in ARRAYS)
    lines.extend(f'  drop mark{i};' for i in range(len(case['calls'])))
    return '\n'.join(lines + ['}', '']), cells, limit


def observe(lines, count):
    drops = {}
    for line in lines:
        if line.startswith('drop '):
            words = json.loads(re.search(r'words=(\[.*?\])', line)[1])
            drops[line.split()[1]] = words, fields(line)['capacity']
    exits = []
    for i in range(count):
        mark, cap = drops[f'mark{i}']
        exits.append(TAGS[mark[0]] if cap == 1 and len(mark) == 1 and mark[0] < len(TAGS) else None)
    return dict(arrays=[drops[name][0] for name in ARRAYS],
                capacities=[drops[name][1] for name in ARRAYS], exits=exits)


def account(lines, cells, limit, count):
    total = peak = 0
    calls = []
    balanced = True
    for line in lines[:-1]:
        event, state = line.split(' | ')
        row = fields(state)
        total += row['work']
        peak = max(peak, row['cells'], row.get('during', 0))
        balanced &= total + row['free'] + row['host'] + row['held'] == STEPS
        if event.startswith('call process('):
            cost = fields(event)
            before = previous['cells']
            capacity = before - 2*count - 1
            extra = max(0, row.get('during', row['cells']) - before)
            balanced &= (calls != [] or before == cells) and cost['need'] <= 300*capacity+512
            balanced &= cost['need'] == cost['spent'] + cost['returned']
            balanced &= cost['spent'] == row['work'] and extra <= 4*capacity+4
            calls.append(dict(need=cost['need'], spent=cost['spent'], refund=cost['returned'],
                              free_cells=limit-before, extra=extra))
        previous = row
    balanced &= fields(lines[-1]) == dict(host=0, free=STEPS-total, work=total, burned=0)
    balanced &= peak <= limit and row['held'] == row['slots'] == row['cells'] == 0
    return dict(balanced=balanced and len(calls) == count, work=total, peak=peak, calls=calls)


def execute(cli, path, case):
    source, cells, limit = program(case)
    path.write_text(source)
    checked, error = run(cli, 'check', path)
    if error:
        return dict(passed=False, check_error=error)
    lines, error = run(cli, 'trace', path)
    if error:
        return dict(passed=False, trace_error=error)
    expected = solve(case)
    actual = observe(lines, len(case['calls']))
    accounting = account(lines, cells, limit, len(case['calls']))
    same = actual == expected
    return dict(passed=same and accounting['balanced'], correct=same, **accounting,
                bound=checked[-1], exits=actual['exits'],
                **({} if same else dict(expected=expected, observed=actual)))


def signature(summary):
    exits = 'exits Decision = ' + ' | '.join(f'{tag}(((array, array), array))' for tag in TAGS)
    head = next((i for i, row in enumerate(summary) if row.startswith('own process(')), None)
    if head is None:
        return dict(interface=False, proof=False)
    rows = [summary[head], *takewhile(lambda line: line.startswith('  '), summary[head+1:])]
    signature = r'own process\(\(\(array, array\), array\), word \w+, word \w+\) returns Decision '
    claims = ('grant <= 300*capacity + 512', 'extra_cells <= 4*capacity + 4', 'frames <= 6')
    certified = any('all inputs' in line and ' verified ' in line
                    and all(clause in line.split(' verified ')[1].split(', ') for clause in claims)
                    for line in rows)
    progress = '  verified progress with 0 free_cells' in rows
    return dict(interface=exits in summary and bool(re.match(signature, rows[0])),
                proof=certified and progress, summary=rows)


def evaluate(cli, source, provider, cases):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        shutil.copy(ROOT / provider / 'gate.vlib', folder)
        library = folder / 'client.vlib'
        shutil.copyfile(source, library)
        summary, error = run(cli, 'check', library)
        if error:
            return dict(check_error=error, passed=0, prefixes=0)
        api = signature(summary)
        path = folder / 'driver.v'
        rows = {}
        passed = prefixes = 0
        for case in cases:
            assert case['calls'] and case['id'] not in rows
            trials = [execute(cli, path, dict(case, calls=case['calls'][:i]))
                      for i in range(1, len(case['calls'])+1)]
            failures = {i: trial for i, trial in enumerate(trials[:-1], 1) if not trial['passed']}
            prefixes += sum(trial['passed'] for trial in trials)
            passed += trials[-1]['passed']
            rows[case['id']] = dict(**trials[-1], prefix_failures=failures)
        return dict(**api, passed=passed, prefixes=prefixes, rows=rows)


def main():
    cli = Path(sys.argv[1]).resolve()
    source = ROOT / 'attempt/client.vlib'
    results = {provider: evaluate(cli, source, provider, CASES) for provider in 'AB'}
    print(json.dumps(results, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
