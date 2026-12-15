"""Run with V_DIAGNOSTICS=short python3 -B score.py /absolute/v path/to/submission.vlib."""
from pathlib import Path
import json
import os
import random
import re
import subprocess
import sys
import tempfile

MAX, SEED, DRAW = 2**32 - 1, 15, 1000000
V, LIB = map(Path, sys.argv[1:])
LIB = LIB.resolve()


def oracle(pending, budget, limit):
    updated = []
    for waiting in pending:
        served = min(waiting, budget, limit)
        updated.append(waiting - served)
        budget -= served
    return updated, budget


def cases():
    yield 'public', [6, 1, 5, 2], [(6, 3), (9, 2)]
    frozen = json.loads(Path(__file__).with_name('cases.json').read_text())
    for c in frozen['cases']:
        p, b, m = c['pending'], c['budget'], c['limit']
        assert oracle(p, b, m) == (c['expected_pending'], c['expected_unused'])
        yield 'private', p, [(b, m)]
    r = random.Random(SEED)
    for n in (0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 129):
        yield 'seeded', [r.randrange(20) for _ in range(n)], [
            (r.randrange(6*n+1), r.randrange(1, 10)), (10*n+1, r.randrange(1, 21))]
        edges = [0, 1, 2**31-1, 2**31, MAX-1, MAX]
        yield 'seeded', [r.choice(edges + [r.getrandbits(32)]) for _ in range(n)], [
            (MAX, r.choice(edges[1:])), (r.getrandbits(32), r.getrandbits(32))]


def run(action, path, draw=None):
    opts = [] if draw is None else ['--steps', str(draw), '--draw', str(draw)]
    return subprocess.run([V, action, path, *opts], capture_output=True, text=True, timeout=20)


def error(proc, client):
    return (proc.stderr or proc.stdout).strip().replace(str(client), 'client.v').replace(str(LIB), 'library.vlib')


def fields(line):
    result = {k: int(v) for k, v in re.findall(r'([a-z-]+)=(\d+)', line)}
    if 'words=' in line:
        result['words'] = json.loads(re.search(r'words=(\[[^]]*\])', line)[1])
    return result


def funding(client, work):
    report = run('funding', client)
    if report.returncode:
        return dict(error=error(report, client))
    amounts = fields(report.stdout)
    minimum = amounts['minimum-initial']
    exact = run('trace', client, minimum)
    below = run('funding', client, minimum - 1)
    gate = amounts['gate']
    need = f'need {gate} free steps, only {gate-1} guaranteed'
    return dict(amounts, work_bound=int(re.search(r'work<=(\d+)', report.stdout)[1]),
                exact_ok=exact.returncode == 0 and fields(exact.stdout.splitlines()[-1])['work'] == work,
                below_rejected=below.returncode == 1 and need in error(below, client))


def inspect(client, check, trace, pending, ticks):
    n = len(pending)
    capacity = 1 << (n-1).bit_length() if n else 0
    expected_peak = 1 + capacity + capacity//2
    peak = fields(check.split('peak ')[-1])
    lines = trace.splitlines()
    events, total = list(map(fields, lines[:-1])), fields(lines[-1])
    calls, drop = events[n+2:-1], events[-1]
    # Array header, pushes, plus 1 + old capacity for each resize.
    setup = 1 + n + capacity + max(0, capacity.bit_length()-1)
    ledger = (len(calls) == len(ticks) and sum(e['work'] for e in events[:n+2]) == setup
              and peak['cells'] == expected_peak and peak['slots'] == 0 and peak['frames'] >= 1
              and max(e.get('during', e['cells']) for e in events) == expected_peak)
    work = 0
    for e in events:
        if 'reserved' in e:
            ledger &= work + 1 + e['reserved'] <= DRAW
        work += e['work']
        ledger &= e['host'] == e['held'] == e['burned'] == e['slots'] == 0 and work + e['free'] == DRAW
    ledger &= total == dict(host=0, free=DRAW-work, work=work, burned=0)
    ledger &= work <= int(re.search(r'pool work<=(\d+)', check)[1])
    ledger &= lines[-2].startswith('drop pending ') and drop['cells'] == 0 and drop['work'] == 1
    ledger &= drop['words'] == calls[-1]['words']
    wrong = []
    for i, ((budget, limit), receipt) in enumerate(zip(ticks, calls), 1):
        pending, unused = oracle(pending, budget, limit)
        ledger &= receipt['reserved'] == receipt['spent'] + receipt['returned']
        ledger &= receipt['work'] == receipt['spent'] + 1 and receipt['length'] == n
        ledger &= receipt['capacity'] == capacity and receipt['cells'] == 1 + capacity
        if pending != receipt['words']:
            wrong.append((i, 'pending', pending, receipt['words']))
        if unused != receipt.get('result'):
            wrong.append((i, 'unused', unused, receipt.get('result')))
    detail = dict(calls=calls, peak=peak, draw=DRAW, setup_work=setup, drop=drop, total=total,
                  pair_work=sum(c['work'] for c in calls))
    return ledger, wrong, detail


def score(client):
    library = run('check', LIB)
    if library.returncode:
        return dict(status='library_rejected', error=error(library, client))
    report = dict(library=library.stdout.strip().splitlines(), seed=SEED)
    groups = {}
    for group, p, ticks in cases():
        counts = groups.setdefault(group, dict(clients=0, admitted=0, ledger_ok=0, correct=0,
                                               ticks=0, pending_wrong=0, unused_wrong=0))
        counts['clients'] += 1
        commands = [f'push pending {x};' for x in p] + [f'call serve(pending, {b}, {m});' for b, m in ticks]
        client.write_text(f'''pool steps {DRAW} cells 1024 slots 0 frames 64 {{
  use "{os.path.relpath(LIB, client.parent)}";
  draw {DRAW}; array pending;
  {' '.join(commands)}
  drop pending;
}}
''')
        check = run('check', client)
        if check.returncode:
            report.setdefault('first_rejection', error(check, client))
            continue
        counts['admitted'] += 1
        trace = run('trace', client)
        if trace.returncode:
            report.setdefault('first_trace_failure', error(trace, client))
            continue
        ledger, wrong, detail = inspect(client, check.stdout, trace.stdout, p, ticks)
        counts['ticks'] += len(detail['calls'])
        counts['ledger_ok'] += int(ledger)
        counts['correct'] += int(not wrong)
        for tick, field, want, got in wrong:
            counts[field + '_wrong'] += 1
            counts.setdefault('first_wrong', dict(client=counts['clients'], tick=tick, field=field,
                                                  expected=want, actual=got))
        if group == 'public':
            detail['funding'] = funding(client, detail['total']['work'])
            report['example'] = detail
    report['groups'] = groups
    return report


with tempfile.TemporaryDirectory() as d:
    print(json.dumps(score(Path(d)/'client.v'), sort_keys=True, indent=2))
