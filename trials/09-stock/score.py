"""Replay both original submissions using the public V command line."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def run(cli, path, command):
    proc = subprocess.run([cli, command, path.name], cwd=path.parent, text=True,
                          capture_output=True, timeout=20)
    if proc.returncode:
        return None, proc.stderr.strip().replace(str(path.parent), '<kit>')
    if proc.stderr:
        raise RuntimeError(proc.stderr)
    return proc.stdout.splitlines(), None


def fields(line):
    return {name: int(n) for name, n in re.findall(r'(\w+)=(\d+)', line)}


def ledger(lines, steps, cells):
    """Account at each instruction, including transfers of held credits."""
    work = peak = 0
    calls = []
    ok = True
    for line in lines[:-1]:
        event, state = line.split(' | ')
        row = fields(state)
        work += row['work']
        peak = max(peak, row['cells'], row.get('during', 0))
        ok &= work + row['free'] + row['held'] + row['host'] == steps
        if event.startswith('call '):
            calls.append(dict(op=event.split('(')[0][5:], **fields(event)))
    final = fields(lines[-1])
    ok &= final == dict(host=0, free=steps-work, work=work, burned=0)
    ok &= row['cells'] == row['held'] == row['slots'] == 0 and peak <= cells
    return dict(balanced=ok, work=work, peak=peak, calls=calls)


CAP = {'stockOpen': 16, 'stockMove': 256, 'stockClose': 16}
EXITS = ('Moved', 'Missing', 'Insufficient', 'Overflow')
STEPS = 100000
HELPERS = """
  use "stock.vlib";
  own fn kitCapacity(array, word n) returns array {
    reserve n;
    match { ready { cancel; } refused {} }
  }
  own fn kitObserve(StockMove, array) returns (StockPair, array) {
    match first {
""" + ''.join(f'      {tag} {{ second {{ commit({i}); match {{ ok {{}} short {{}} }} }} }}\n'
              for i, tag in enumerate(EXITS)) + """    }
  }
"""


def program(case, *, tight=False, released=None):
    # A separate, initialized one-word observation slot per operation.
    # All slots and input capacities remain live until every pair closes.
    body = [f'draw {STEPS};']
    cells = 0
    adjustments = iter(released or [])

    def call(fn, dest, args):
        command = f'let {dest} = call {fn}({args});'
        if released is not None:
            amount = next(adjustments)
            command = f'release {amount}; {command} draw {amount};'
        body.append(command)

    for i, pair in enumerate(case['pairs']):
        for key, cap in zip(('left', 'right'), pair['capacities']):
            name = key + str(i)
            body.extend([f'array {name};', f'let {name} = call kitCapacity({name}, {cap});'])
            body.extend(f'push {name} {value};' for value in pair[key])
            cells += 1 + cap
    for i, _ in enumerate(case['moves']):
        body.append(f'array mark{i}; push mark{i} 99;')
        cells += 2
    for i in range(len(case['pairs'])):
        call('stockOpen', f'pair{i}', f'left{i}, right{i}')
    for i, m in enumerate(case['moves']):
        pair = 'pair' + str(m['pair'])
        call('stockMove', 'result', f"{pair}, {m['sku']}, {m['amount']}, {m['reverse']}")
        body.append(f'let ({pair}, mark{i}) = call kitObserve(result, mark{i});')
    for i in range(len(case['pairs'])):
        call('stockClose', f'(left{i}, right{i})', f'pair{i}')
    for i in range(len(case['pairs'])):
        body.append(f'drop left{i}; drop right{i};')
    for i, _ in enumerate(case['moves']):
        body.append(f'drop mark{i};')
    limit = cells if tight else cells + 1000
    frames = 4 if tight else 64
    source = f'pool steps {STEPS} cells {limit} slots 0 frames {frames} {{\n'
    return source + HELPERS + '\n  ' + '\n  '.join(body) + '\n}\n', cells, limit


def observe(case, lines):
    drops = {}
    for line in lines:
        if line.startswith('drop '):
            words = json.loads(re.search(r'words=(\[.*?\])', line)[1])
            drops[line.split()[1]] = words, fields(line)['capacity']
    pairs = []
    for i in range(len(case['pairs'])):
        a, b = drops[f'left{i}'], drops[f'right{i}']
        pairs.append(dict(left=a[0], right=b[0], capacities=[a[1], b[1]]))
    exits = [EXITS[drops[f'mark{i}'][0][0]] for i in range(len(case['moves']))]
    return dict(pairs=pairs, exits=exits)


def execute(cli, path, case, tight=False, released=None):
    source, cells, limit = program(case, tight=tight, released=released)
    path.write_text(source)
    checked, error = run(cli, path, 'check')
    if error:
        return dict(passed=False, check_error=error)
    lines, error = run(cli, path, 'trace')
    if error:
        return dict(passed=False, trace_error=error)
    accounting = ledger(lines, STEPS, limit)
    calls = [r for r in accounting.pop('calls') if r['op'] in CAP]
    pre = [fields(lines[i-1]) for i, line in enumerate(lines)
           if any(line.startswith('call ' + name + '(') for name in CAP)]
    assert len(pre) == len(calls) == 2*len(case['pairs']) + len(case['moves'])
    setup = pre[0]['cells'] == cells
    actual = observe(case, lines)
    same = actual == case['expected']
    gates = all(row['free'] == CAP[c['op']] for row, c in zip(pre, calls))
    if tight:
        setup &= all(row['cells'] == cells for row in pre)
    ok = same and setup and accounting['balanced'] and (released is None or gates)
    return dict(passed=ok, correct=same, setup=setup, **accounting, calls=calls,
                bound=checked[-1], **({} if same else {'observed': actual}),
                **({'exact_grants': gates} if released is not None else
                   {'release': [row['free'] - CAP[c['op']] for row, c in zip(pre, calls)]}))


def budget(cli, path, case):
    trial = execute(cli, path, case, tight=True)
    if 'release' not in trial:
        return trial
    return execute(cli, path, case, tight=True, released=trial['release'])


def interface(summary):
    rows = ['linear StockPair (opaque)',
            'exits StockMove = ' + ' | '.join(tag+'(StockPair)' for tag in EXITS)]
    heads = ['own stockOpen((array, array)) returns StockPair ',
             'own stockMove(StockPair, word sku, word amount, word reverse) returns StockMove ',
             'own stockClose(StockPair) returns (array, array) ']
    return all(row in summary for row in rows) and all(
        any(line.startswith(head) for line in summary) for head in heads)


def ceilings(summary, fn):
    # Accept a constant checked summary or an unconditional verified clause.
    facts = {'grant': False, 'extra_cells': False, 'frames': False}
    active = False
    for line in summary:
        if not line.startswith(' '):
            active = line.startswith('own ' + fn + '(')
            if active:
                match = re.search(r' grant at_most (.*?) extra_cells at_most (.*?) frames (\d+)$', line)
                for key, value, limit in zip(facts, match.groups(), (CAP[fn], 0, 4)):
                    facts[key] = value.isdigit() and int(value) <= limit
        elif active and line.startswith('  all inputs ') and ' verified ' in line:
            for item in line.split(' verified ')[1].split(', '):
                for key, limit in zip(facts, (CAP[fn], 0, 4)):
                    match = re.fullmatch(key + r' <= (\d+)', item)
                    if match and int(match[1]) <= limit:
                        facts[key] = True
    return facts


def evaluate(cli, source, cases):
    with tempfile.TemporaryDirectory() as tmp:
        library = Path(tmp) / 'stock.vlib'
        shutil.copyfile(source, library)
        summary, error = run(cli, library, 'check')
        if error:
            return dict(check_error=error, points=0)
        path = Path(tmp) / 'driver.v'
        signatures = interface(summary)
        rows = {}
        for case in cases:
            normal = execute(cli, path, case)
            normal.pop('release', None)
            # The same open/close cycle with no intervening movement isolates
            # both boundary operations even when a move is incorrect.
            cycle = dict(case, moves=[], expected=dict(pairs=case['pairs'], exits=[]))
            idle = budget(cli, path, cycle)
            tight = budget(cli, path, case) if case['moves'] else idle
            rows[case['name']] = dict(normal=normal, tight=tight, idle=idle)
        counts = {k: sum(row[k]['passed'] for row in rows.values()) for k in ('normal','tight','idle')}
        resource = {}
        for name in CAP:
            caps = ceilings(summary, name)
            correct = counts['tight' if name == 'stockMove' else 'idle'] == len(rows)
            pts = (2 + 3*caps['grant'] + 3*caps['extra_cells'] + 2*caps['frames']) if correct else 0
            resource[name] = dict(**caps, budget_cases_passed=correct, points=pts)
        points = 10*signatures + 60*counts['normal']/len(rows) + sum(r['points'] for r in resource.values())
        return dict(summary=summary, interface=signatures, counts=counts, resource=resource,
                    points=points, results=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    args = parser.parse_args()
    cases = json.loads((ROOT / 'hidden/cases.json').read_text())
    results = {tag: evaluate(args.cli.resolve(), ROOT / 'attempt' / tag / 'stock.vlib', cases)
               for tag in ('A', 'B')}
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
