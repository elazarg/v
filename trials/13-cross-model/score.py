"""Generate the sealed schedules or score a provider against frozen answers."""
import json
from pathlib import Path
from random import Random
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import oracle

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tests'))
from selection_baseline import fields, array_words
from shortlist import invoke, require


def inputs():
    yield from oracle.cases()
    rng = Random(0xC0A1E5CE)
    high = 2**31
    for n in range(32):
        for kind in range(3):
            if kind == 0:
                a = [rng.getrandbits(32) for _ in range(n)]
            elif kind == 1:
                a = [[5, 7, 5, 7 + high, 0, 0, 2*high-1, high][i % 8] for i in range(n)]
            else:
                # Adjacent ranges, packet ends, dirty spare records, odd tails.
                a = []
                start = rng.randrange(12)
                for _ in range(rng.randrange(n//2 + 1)):
                    count = rng.randrange(1, 12)
                    a.extend([start, count + (high if rng.randrange(4) == 0 else 0)])
                    start += count
                a = (a + [5, 0] + [rng.getrandbits(32) for _ in range(n)])[:n]
            yield a, rng.choice([0, 4, 7, 16]), rng.randrange(9), 0, rng.choice([0, 8, high])


def outputs(a, order, args, mutant=None):
    a = a.copy()
    for name, pair in zip(order, args):
        result = mutant(name, a, *pair) if mutant else getattr(oracle, name)(a, *pair)
        yield [result, a.copy()]


def generate():
    for a, x, y, u, v in inputs():
        for order in (['opA', 'opB'], ['opB', 'opA']):
            args = [[x, y], [u, v]]
            yield [a, order, args, list(outputs(a, order, args))]


def checked(cli, path):
    # The negative control also publishes the reference work and frame limits.
    for args in [(), ('--against', HERE / 'control.vlib', 'opA', 'opB')]:
        proc = subprocess.run([cli, 'check', path, *args], text=True, capture_output=True, timeout=30)
        if proc.returncode:
            require(proc.returncode > 0 and proc.stderr.strip(), proc)
            return proc.stderr.strip().replace(str(path), path.name)
    return None


def run_pair(cli, pool, row):
    a, order, args, expected = row
    n = len(a)
    limit = 160*n + 128
    budget = 2*limit + 4*n + 32
    writes = '\n'.join(f'write buf {i} {w};' for i, w in enumerate(a))
    calls = '\n'.join(f'call {name}(buf, {x}, {y});' for name, (x, y) in zip(order, args))
    pool.write_text(f'''pool steps {budget} cells {n+1} slots 0 frames 1 {{
      use "provider.vlib";
      own fn trialInit(array, word n) returns array {{
        reserve n; match {{ ready {{ fill 0; }} refused {{}} }}
      }}
      draw {budget}; array buf;
      let buf = call trialInit(buf, {n});
      {writes}
      {calls}
      drop buf;
    }}''')
    lines = invoke(cli, 'trace', pool).splitlines()
    spent = 0
    observed = []
    for line in lines[:-1]:
        action, ledger = line.split(' | ')
        meter = fields(ledger)
        spent += meter['work']
        require(meter['free'] == budget - spent and meter['held'] == meter['slots'] == 0, line)
        if action.startswith('call op'):
            got = fields(action)
            require(action.startswith('call ' + order[len(observed)] + '('), line)
            require(got['reserved'] == got['spent'] + got['returned'] <= limit, line)
            require(meter['work'] == 1 + got['spent'], line)
            require(meter['cells'] == meter.get('during', n+1) == n+1, line)
            require(got['capacity'] == got['length'] == n, line)
            observed.append([got['result'], array_words(action)])
    require(len(observed) == 2 and fields(lines[-2])['cells'] == 0, lines)
    require(fields(lines[-1]) == dict(host=0, free=budget-spent, work=spent, burned=0), lines[-1])
    return observed == expected


def score(cli, library, rows):
    error = checked(cli, library)
    if error:
        return dict(accepted=False, diagnostic=error, passed=0)
    with TemporaryDirectory() as tmp:
        shutil.copyfile(library, Path(tmp) / 'provider.vlib')
        pool = Path(tmp) / 'schedule.v'
        return dict(accepted=True, passed=sum(run_pair(cli, pool, row) for row in rows))


def main(cli, library):
    rows = json.loads((HERE / 'cases.json').read_text())
    require(rows == list(generate()), 'oracle drift')
    killed = {name: sum(list(outputs(a, order, args, mutant)) != expected
                        for a, order, args, expected in rows)
              for name, mutant in oracle.MUTANTS.items()}
    control = score(cli, HERE / 'control.vlib', rows)
    require(control['accepted'] and control['passed'] < len(rows), control)
    print(json.dumps(dict(schedules=len(rows), mutant_failures=killed, control=control,
                          submission=score(cli, library, rows)), indent=2))


if __name__ == '__main__':
    if sys.argv[1:] == ['--generate']:
        print('[\n' + ',\n'.join(map(json.dumps, generate())) + '\n]')
    else:
        main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
