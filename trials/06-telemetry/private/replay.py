"""Replay trial 06 on its original loader, fixtures, and receipt checks."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from hidden.reference import output as reference
from score import LIMIT, ROOT, fields, measure, oracle, program, run, verify


def check_space_boundary(cli, folder):
    # The loaded array occupies one header and two data cells.
    data = [0, LIMIT - 1]
    args = [0, LIMIT - 1, 0, LIMIT, 2 * LIMIT - 1]
    source = program(data, args)
    path = folder / 'boundary.v'
    path.write_text(source.replace('cells 1024', 'cells 5'))
    run(cli, folder, 'check', path.name)
    trace = run(cli, folder, 'trace', path.name)
    calls = [fields(line.split(' | ')[1]) for line in trace if line.startswith('call ')]
    expected_ledger = [(5, 2)] * (len(args) + 1) + [(3, 0)]
    if [(state['cells'], state['held']) for state in calls] != expected_ledger:
        raise ValueError(calls)

    path.write_text(program(data, []).replace('cells 1024', 'cells 4'))
    try:
        run(cli, folder, 'check', path.name)
    except ValueError as error:
        if 'save requires one free cell' not in str(error):
            raise
    else:
        raise ValueError('open succeeded with only one private cell available')
    return {'array_cells': 3, 'accepted_capacity': 5, 'rejected_capacity': 4}


def audit_accesses(cli, folder, data, args):
    result = subprocess.run([cli, 'trace-index', 'trial.v'], cwd=folder, timeout=25,
                            text=True, capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.strip() or result.stdout.strip())
    events = ['call openSession']
    for pos in range(len(args)):
        events.append('call tick')
        if pos >= len(data):
            continue
        events.append(f'load {pos}')
        if pos > 0 and args[pos] <= data[pos] and args[pos - 1] <= data[pos - 1]:
            events += [f'store {pos}', f'store {pos - 1}']
    events.append('call closeSession')
    observed = result.stderr.splitlines()
    if observed != events:
        raise ValueError(('unexpected indexed access events', events, observed))


def replay(cli, folder):
    for manifest in ('task.sha256', 'submission.sha256', 'protocol.sha256', 'scorer.sha256'):
        verify(manifest)
    shutil.copyfile(HERE / 'session.vlib', folder / 'session.vlib')
    contracts = run(cli, folder, 'check', 'session.vlib')
    cases = json.loads((ROOT / 'hidden/cases.json').read_text())

    max_grant = dict.fromkeys(('openSession', 'tick', 'closeSession'), 0)
    max_spent = max_grant.copy()
    max_extra = max_held = max_frames = prefixes = 0
    for case in cases:
        data, args = case['data'], case['args']
        if oracle(data, args) != case['output']:
            raise ValueError(f"wrong sealed fixture {case['id']}")
        previous = data
        for stop in range(len(args) + 1):
            label = (case['id'], stop)
            prefix = args[:stop]
            expected = oracle(data, prefix)
            if expected != reference(data, prefix):
                raise ValueError((label, 'the two references disagree'))
            result = measure(cli, folder, data, prefix, expected)
            if not all(result[key] for key in ('correct', 'cleaned', 'within_limits')):
                raise ValueError((label, result))
            if result['extra_cells'] != 2 or result['held'] != 2:
                raise ValueError((label, 'unexpected private state footprint', result))
            try:
                audit_accesses(cli, folder, data, prefix)
            except ValueError as error:
                raise ValueError((label, str(error))) from error

            # Compare returned arrays from consecutive prefix runs. The source
            # audit additionally accounts for reads and any same-value writes.
            current = result['output']
            changed = {i for i, (a, b) in enumerate(zip(previous, current, strict=True)) if a != b}
            allowed = set(range(max(0, stop - 2), stop)) if stop <= len(data) else set()
            if not changed <= allowed:
                raise ValueError((label, 'out-of-range change', changed - allowed))
            previous = current

            for name, amount in result['max_need'].items():
                max_grant[name] = max(max_grant[name], amount)
            for name, amount in result['max_spent'].items():
                max_spent[name] = max(max_spent[name], amount)
            max_extra = max(max_extra, result['extra_cells'])
            max_held = max(max_held, result['held'])
            max_frames = max(max_frames, result['frames'])
            prefixes += 1

    return dict(contracts=contracts, fixture_endpoints=len(cases),
                prefixes_including_endpoints=prefixes, indexed_access_prefixes=prefixes,
                max_observed_grant=max_grant,
                max_observed_spent=max_spent, max_observed_extra_cells=max_extra,
                max_observed_held=max_held, max_observed_frames=max_frames,
                space_boundary=check_space_boundary(cli, folder))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(sys.argv[1]).resolve(), Path(tmp)), indent=2))
