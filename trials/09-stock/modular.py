"""Post-trial contract client and a deliberately incorrect provider control."""
import json
from pathlib import Path
import shutil
import sys
import tempfile

from score import ROOT, STEPS, fields, ledger, observe, run


def driver(case):
    # Close after every operation. Only ordinary array owners survive between calls.
    cells = 2 * len(case['moves'])
    body = []
    for i, pair in enumerate(case['pairs']):
        for side, capacity in zip(('left', 'right'), pair['capacities']):
            cells += 1 + capacity
            name = side + str(i)
            body.append(f'array {name}; let {name} = call prepare({name}, {capacity});')
            body.extend(f'push {name} {word};' for word in pair[side])
    for j in range(len(case['moves'])):
        body.append(f'array mark{j}; push mark{j} 99;')
    for j, move in enumerate(case['moves']):
        i = move['pair']
        owners = f'(left{i}, right{i}), mark{j}'
        args = ', '.join(str(move[k]) for k in ('sku', 'amount', 'reverse'))
        body.append(f'let ({owners}) = call recordedMove({owners}, {args});')
    for i in range(len(case['pairs'])):
        body.append(f'drop left{i}; drop right{i};')
    body.extend(f'drop mark{j};' for j in range(len(case['moves'])))
    return cells, f"""pool steps {STEPS} cells {cells} slots 0 frames 5 {{
  use "client.vlib";
  own fn prepare(array, word n) returns array {{
    reserve n;
    match {{ ready {{ cancel; }} refused {{}} }}
  }}
  draw {STEPS};
""" + '\n'.join(body) + '\n}\n'


def checked(cli, path, command):
    lines, error = run(cli, path, command)
    if error:
        raise RuntimeError(error)
    return lines


def replay(cli, source, cases):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'driver.v'
        client = path.with_name('client.vlib')
        shutil.copyfile(ROOT / client.name, client)
        path.with_name('stock.vlib').write_text(source)
        summary = checked(cli, client, 'check')
        start = next(i for i, row in enumerate(summary) if row.startswith('own recordedMove('))
        failed, costs = [], []
        for case in cases:
            limit, program = driver(case)
            path.write_text(program)
            checked(cli, path, 'check')
            lines = checked(cli, path, 'trace')
            account = ledger(lines, STEPS, limit)
            assert account['balanced']
            before = len(costs)
            for j, row in enumerate(lines):
                if row.startswith('call recordedMove('):
                    assert fields(lines[j-1])['cells'] == limit
                    costs.append(fields(row)['spent'])
            assert len(costs) - before == len(case['moves'])
            actual = observe(case, lines)
            if actual != case['expected']:
                failed.append(dict(name=case['name'], observed=actual))
        return dict(summary=summary[start:], cases=len(cases), failed=failed, costs=costs)


def main(cli):
    cases = json.loads((ROOT / 'hidden/cases.json').read_text())
    cases = [case for case in cases if case['moves']]
    providers = {p: (ROOT / 'attempt' / p / 'stock.vlib').read_text() for p in ('A', 'B')}
    results = {p: replay(cli, source, cases) for p, source in providers.items()}
    assert not results['A']['failed'] and not results['B']['failed']
    # One valid nonzero transfer. The faulty supplier credits the receiver
    # without subtracting from the sender, preserving the operation's shape.
    source = providers['A']
    assert source.count('(count - amount)') == 1
    faulty = source.replace('(count - amount)', '(count - 0)')
    from hidden.oracle import evaluate, move, pair
    probe = evaluate('debit', [pair([11], [0])], [move(0, 1)])
    control = {p: replay(cli, text, [probe]) for p, text in [('A', source), ('faulty', faulty)]}
    assert not control['A']['failed'] and control['faulty']['failed']
    assert all(r['summary'] == results['A']['summary'] for r in [*results.values(), *control.values()])
    print(json.dumps(dict(providers=results, control=control, probe=probe), indent=2, sort_keys=True))


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
