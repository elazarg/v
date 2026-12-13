"""Read pool observations independently of the operation under test."""
import json
import re
import subprocess
from pathlib import Path

def run(cli, action, path):
    proc = subprocess.run([cli, action, path], text=True, capture_output=True, timeout=30)
    if proc.returncode:
        raise ValueError(proc.stderr.strip())
    return proc.stdout

def fields(line):
    return {key: int(value) for key, value in re.findall(r'([a-z]+)=(\d+)', line)}

def measure(cli, path):
    checked = run(cli, 'check', path).splitlines()[-1]
    trace = run(cli, 'trace', path).splitlines()
    peak = 0
    calls = []
    work = 0
    for line in trace[:-1]:
        command, ledger = line.split(' | ')
        counts = fields(ledger)
        peak = max(peak, counts['cells'], counts.get('during', 0))
        work += counts['work']
        if command.startswith('call '):
            obs = fields(command)
            if obs['spent'] + obs['returned'] != obs['reserved'] or counts['work'] != obs['spent'] + 1:
                raise ValueError(f'inconsistent refund on {command}')
            calls.append(dict(name=command.split('(')[0][5:], status=command.split(' -> ')[1].split()[0],
                              words=json.loads(command.split('words=')[1]), **obs))
    limits = fields(checked)
    if work != fields(trace[-1])['work'] or peak != limits['cells']:
        raise ValueError(f'inconsistent pool summary for {path}')
    return dict(calls=calls, pool_work=work, peak_cells=peak, reserved_frames=limits['frames'])

def rejection(cli, path, pattern):
    proc = subprocess.run([cli, 'check', path], text=True, capture_output=True, timeout=30)
    if proc.returncode != 1 or pattern not in proc.stderr:
        raise ValueError(f'expected a rejection containing {pattern!r}, got {proc}')
    return proc.stderr.strip().split(': ', 1)[-1]

def check_boundaries(cli, path, data):
    """Check one-step-short admission for the first call and one-frame-short admission."""
    trace = run(cli, 'trace', path).splitlines()
    cost_before = 0
    for line in trace:
        if line.startswith('call '):
            break
        cost_before += fields(line.split(' | ')[1])['work']
    # Single initial draw, no other transfers before this call. Remove the invocation tick.
    draw = cost_before + data['calls'][0]['reserved']
    source = path.read_text()
    short = path.with_name('short.v')
    short.write_text(re.sub(r'draw \d+;', f'draw {draw};', source, count=1))
    fuel = rejection(cli, short, 'free steps')
    frames = data['reserved_frames']
    short.write_text(re.sub(r'frames \d+', f'frames {frames-1}', source, count=1))
    depth = rejection(cli, short, 'frames')
    short.unlink()
    return dict(fuel=fuel, frames=depth)
