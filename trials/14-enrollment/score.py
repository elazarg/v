"""Compare V receipts, owner distribution and cleanup against a roster model."""
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tests'))
from selection_baseline import array_words, fields
from shortlist import invoke, require

LIMIT = 100000
NAMES = ['inquire', 'acceptSlot', 'releaseSlot']


def cases():
    for a, b, key in [
        ([], [], 0), ([7], [9], 42), ([1], [2], 1), ([1], [2], 2),
        ([1], [1], 1), ([4, 4, 6], [4, 7], 4), ([1, 2, 3], [], 3),
        ([2, 3, 1], [7, 9, 8], 1), ([], [2, 3], 1),
        ([1, 2], [8, 9, 10], 2**32-1), ([2**32-1, 0], [1, 2], 2**32-1),
        ([0, 1, 2, 3], [5, 6, 7, 8], 0), ([2, 3, 4, 5], [6, 7], 0),
    ]:
        for extra in range(2*(len(a) + len(b)) + 3):
            yield a, b, key, extra


def model(a, b, key, free):
    data = [a.copy(), b.copy()]
    cap = [len(a), len(b)]
    opened = []
    for i, row in enumerate(data):
        if key in row:
            continue
        need = max(1, 2*len(row))
        if need > free:
            break
        free -= need - cap[i]
        cap[i] = need
        opened.append(i)
    else:
        for i in opened:
            data[i].append(key)
    return list(zip(data, cap))


def program(a, b, key, extra):
    lines = [f'pool steps {LIMIT} cells {2+len(a)+len(b)+extra} slots 0 frames 3 {{',
             'use "client.vlib";',
             'own fn seed(array, word n) returns array { reserve n;',
             'match { ready { fill 0; } refused {} } }', f'draw {LIMIT};']
    for name, row in [('a', a), ('b', b)]:
        lines.append(f'array {name}; let {name} = call seed({name}, {len(row)});')
        lines.extend(f'write {name} {i} {x};' for i, x in enumerate(row))
    lines.extend([f'let (a, b) = call enroll(a, b, {key});', 'drop a; drop b;', '}'])
    return '\n'.join(lines)


def score(cli, pool, case):
    pool.write_text(program(*case))
    lines = invoke(cli, 'trace', pool).splitlines()
    used = 0
    for line in lines[:-1]:
        action, ledger = line.split(' | ')
        m = fields(ledger)
        used += m['work']
        require(m['free'] == LIMIT - used and m['held'] == m['slots'] == 0, line)
    call, ledger = lines[-4].split(' | ')
    r = fields(call)
    require(call.startswith('call enroll(') and r['need'] == r['spent'] + r['returned']
            and r['spent'] == fields(ledger)['work'] and r['held'] == 0, call)
    cap = 1 + len(case[0]) + len(case[1])
    require(r['need'] <= 100*cap+200 and fields(lines[-2])['cells'] == 0, lines)
    require(fields(lines[-1]) == dict(host=0, free=LIMIT-used, work=used, burned=0), lines[-1])
    result = [(array_words(line), fields(line)['capacity']) for line in lines[-3:-1]]
    return result == model(*case), r['spent']


def replay(cli, candidate):
    reference = HERE / 'A/roster.vlib'
    rows = list(cases())
    results = {}
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        client = directory / 'client.vlib'
        shutil.copyfile(candidate, client)
        provider = directory / 'roster.vlib'
        # The sealed client summary deliberately hides its dependencies.
        # Inspect the same declaration in a separate scope exporting both.
        inspect = directory / 'inspect.vlib'
        inspect.write_text('use "client.vlib";\nuse "roster.vlib";\n')
        for name in ('A', 'B', 'control'):
            source = reference if name == 'control' else HERE / name / 'roster.vlib'
            text = source.read_text()
            if name == 'control':
                require(text.count('fill id;') == 1, text)
                text = text.replace('fill id;', 'fill 0;')
            provider.write_text(text)
            invoke(cli, 'check', provider, '--against', reference, *NAMES)
            summary = invoke(cli, 'check', client)
            deps = invoke(cli, 'check', inspect).split('own enroll(', 1)[1]
            for op in NAMES:
                require('uses contract ' + op in deps, deps)
            require('uses linked' not in summary and 'verified progress with 0 free_cells' in summary,
                    summary)
            if name == 'A':
                baseline = summary
            else:
                require(summary == baseline, summary)
            results[name] = [score(cli, directory / 'run.v', row) for row in rows]
    passed = {name: sum(ok for ok, _ in values) for name, values in results.items()}
    return dict(cases=len(rows), passed=passed, different_work=sum(
        a[1] != b[1] for a, b in zip(results['A'], results['B'])))


if __name__ == '__main__':
    print(json.dumps(replay(Path(sys.argv[1]).resolve(), HERE / 'client.vlib'), indent=2))
