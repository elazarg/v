"""Evaluate sealed V templates without using the oracle to compute any inputs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent

def verify(path):
    for line in path.read_text().splitlines():
        digest, name = line.split('  ', 1)
        if sha256((path.parent/name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'changed file {name}')

def fields(line):
    return {k:int(v) for k,v in re.findall(r'([a-z]+)=(\d+)',line)}

def run(cli, folder, op, args, short=False):
    path = folder/'trial.v'
    source = client.render(op, args)
    path.write_text(source)
    def invoke(action):
        return subprocess.run([cli,action,path],capture_output=True,text=True,timeout=30)
    checked = invoke('check')
    if checked.returncode:
        raise ValueError(checked.stderr)
    trace = invoke('trace')
    if trace.returncode:
        raise ValueError(trace.stderr)
    limits = fields(checked.stdout.splitlines()[-1])
    bill = work = peak = used = refunded = 0
    first = None
    dropped = {}
    for line in trace.stdout.splitlines():
        if line.startswith('total '):
            if work != fields(line)['work'] or peak != limits['cells']:
                raise ValueError('pool accounting mismatch')
            continue
        cmd, ledger = line.split(' | ')
        counters = fields(ledger)
        peak = max(peak, counters['cells'], counters.get('during',0))
        if cmd.startswith('call '):
            call = fields(cmd)
            if ' -> ok ' not in cmd or call['spent'] + call['returned'] != call['reserved']:
                raise ValueError(f'unexpected completion {cmd}')
            if call['spent'] + 1 != counters['work']:
                raise ValueError('dispatch accounting mismatch')
            if first is None:
                first = work + call['reserved']
            bill += call['reserved'] + 1
            used += counters['work']
            refunded += call['returned']
        if cmd.startswith('drop '):
            dropped[cmd.split()[1]] = (json.loads(cmd.split('words=')[1]), fields(cmd)['capacity'])
        work += counters['work']
    if used + refunded != bill or first is None:
        raise ValueError('missing loan or bad refund')
    for name, expected in zip(client.NAMES[op], (arg for arg in args if isinstance(arg,list)), strict=True):
        if dropped[name][0] != expected:
            raise ValueError(f'mutated {name}')
    if short:
        path.write_text(source.replace('draw 10000000;', f'draw {first};'))
        failure = invoke('check')
        if failure.returncode != 1 or 'free steps' not in failure.stderr:
            raise ValueError('expected one-step-short preflight rejection')
        path.write_text(source.replace('frames 2','frames 1'))
        failure = invoke('check')
        if failure.returncode != 1 or 'frames' not in failure.stderr:
            raise ValueError('expected one-frame-short preflight rejection')
    words, cap = dropped['out']
    return words, dict(charged_calls=used, quoted_calls=bill, pool_work=work, pool_peak_cells=peak,
                       frames=limits['frames'], output_capacity=cap, output_length=len(words))

def evaluate(cli, folder):
    shutil.copyfile(HERE/'attempt/selection.vlib',folder/'selection.vlib')
    stats = {}
    for i, row in enumerate(json.loads((HERE/'task/hidden.json').read_text())):
        op = row['operation']
        s = stats.setdefault(op,dict(cases=0,admitted=0,matched=0))
        s['cases'] += 1
        try:
            words, obs = run(cli,folder,op,row['args'],s['admitted']==0)
        except ValueError as error:
            s.setdefault('failure',dict(index=i,error=str(error)))
            continue
        s['admitted'] += 1
        if words == row['expected']:
            s['matched'] += 1
        else:
            s.setdefault('failure',dict(index=i,actual=words))
        for metric, value in obs.items():
            lo, hi = s.setdefault('ranges',{}).get(metric,(value,value))
            s['ranges'][metric] = [min(value,lo),max(value,hi)]
    scaling = {}
    for n in [8,16,32,64,128]:
        xs = list(range(n))
        scaling[n] = {}
        for label, op, args in [('zero','nsmallest',[0,xs]),('one','nsmallest',[1,xs]),
                                ('all','nsmallest',[n,xs]),('merge','merge',[[],xs]),
                                ('two_lists','cheapest_quotes',[n,xs,xs])]:
            _, obs = run(cli,folder,op,args)
            scaling[n][label] = [obs['charged_calls'],obs['quoted_calls'],obs['output_capacity']]
    return dict(operations=stats,scaling=scaling)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli',type=Path)
    parser.add_argument('--verify',action='store_true')
    args = parser.parse_args()
    verify(HERE/'task.sha256')
    verify(HERE/'task/SHA256SUMS')
    verify(HERE/'sealed.sha256')
    if args.verify and sha256(args.cli.read_bytes()).hexdigest() != json.loads((HERE/'before.json').read_text())['cli_sha256']:
        raise SystemExit('Frozen verification requires the recorded CLI.')
    sys.path.insert(0,str(HERE))
    from attempt import client
    with tempfile.TemporaryDirectory() as tmp:
        report = evaluate(args.cli.resolve(),Path(tmp))
    text = json.dumps(report,indent=2)+'\n'
    if args.verify and text != (HERE/'results.json').read_text():
        raise SystemExit('Replay differs from recorded measurements')
    print(text,end='')
