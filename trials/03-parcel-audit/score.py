"""Score the sealed client with each provider, changing just the import."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True


def verify(manifest):
    for entry in (HERE / manifest).read_text().splitlines():
        digest, name = entry.split('  ', 1)
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'changed file {name}')


def fields(line):
    return {k: int(v) for k, v in re.findall(r'([a-z]+)(?:[<>]?=)([0-9]+)', line)}


def words(line):
    return json.loads(line.split('words=', 1)[1].split(']', 1)[0] + ']')


def invoke(cli, action, path):
    return subprocess.run([cli, action, path], text=True, capture_output=True, timeout=20)


def prepare(folder, base, provider):
    for name in ('heap', 'descent', 'selection'):
        shutil.copyfile(base / f'{name}.vlib', folder / f'{name}.vlib')
    public = (base / 'shortlist.vlib').read_text()
    if public.count('use "heap.vlib";') != 1:
        raise ValueError('unexpected shortlist binding')
    (folder / 'shortlist.vlib').write_text(public.replace('use "heap.vlib";', f'use "{provider}.vlib";'))


def execute(cli, path, source):
    path.write_text(source)
    checked = invoke(cli, 'check', path)
    if checked.returncode:
        return {'error': checked.stderr.strip().replace(str(path.parent), '<dir>')}
    limits = fields(checked.stdout.splitlines()[-1])
    trace = invoke(cli, 'trace', path)
    if trace.returncode:
        raise ValueError(trace.stderr)
    calls = []
    work = peak = 0
    events = []
    for line in trace.stdout.splitlines():
        if line.startswith('total '):
            total = fields(line)
            break
        event, ledger = line.split(' | ')
        events.append(event)
        state = fields(ledger)
        work += state['work']
        peak = max(peak, state['cells'], state.get('during', 0))
        if event.startswith('call '):
            data = fields(event)
            if data['reserved'] != data['spent'] + data['returned'] or state['work'] != 1 + data['spent']:
                raise ValueError('call accounting mismatch')
            calls.append([event.split('(')[0][5:], event.split(' -> ')[1].split()[0],
                          data['reserved'], data['spent'], data['returned']])
    else:
        raise ValueError('no final balance')
    if work != total['work'] or peak != limits['cells'] or work > limits['work']:
        raise ValueError('pool accounting mismatch')
    return {'limits': limits, 'work': work, 'calls': calls, 'events': events}


def calls_expected(inputs):
    n = len(inputs['weights'])
    p = min(inputs['k'], n // 2)
    if not p:
        return []
    space = inputs['free_cells']
    if space < p:
        return [('smallest', 'full')]
    return [('smallest', 'ok'), ('largest', 'full' if space < 2*p else 'ok')]


def assess_selection(inputs, run):
    expected = calls_expected(inputs)
    calls = [c for c in run['calls'] if c[0] in ('smallest', 'largest')]
    if [(name, status) for name, status, *_ in calls] != expected:
        return False
    data = inputs['weights']
    n = len(data)
    p = min(inputs['k'], n // 2)
    grant = 77*n*n + 113*n + 7
    events = [event for event in run['events']
              if event.startswith(('call smallest(', 'call largest('))]
    for (name, status, reserved, paid, _), event in zip(calls, events, strict=True):
        if reserved != grant or not event.split(')')[0].endswith(f', {p}'):
            return False
        if status == 'full':
            if words(event) or fields(event)['capacity'] or paid > 3:
                return False
        elif words(event) != sorted(data, reverse=name == 'largest')[:p] or fields(event)['capacity'] != p:
            return False
    return True


def exercise(cli, folder, inputs, source):
    path = folder / 'trial.v'
    run = execute(cli, path, source)
    if 'error' in run:
        return run
    run['selection'] = assess_selection(inputs, run)
    # Verify the boundary at the measured peak, independently of any headroom
    # the submitted binder allowed in its header.
    frames = run['limits']['frames']
    narrow = re.sub(r'frames\s+\d+', f'frames {frames-1}', source, count=1)
    path.write_text(narrow)
    run['frame_boundary'] = bool(invoke(cli, 'check', path).returncode) if frames else None
    return run


def cases():
    visible = json.loads((HERE / 'task/spec.md').read_text().split('```json')[1].split('```')[0])
    hidden = json.loads((HERE / 'task/hidden.json').read_text())['cases']
    for group, examples in (('visible', visible), ('hidden', hidden)):
        for i, example in enumerate(examples, 1):
            yield example.get('name', f'{group}-{i}'), example['input'], example['expected']


def summarize(inputs, expected, run):
    if 'error' in run:
        return run
    events = run.pop('events')
    dropped = {event.split()[1]: words(event) for event in events if event.startswith('drop ') and 'words=' in event}
    run['preserved'] = dropped['weights'] == inputs['weights']
    refused = any(status == 'full' and name in ('smallest', 'largest')
                  for name, status, *_ in run['calls'])
    run['result'] = {'status': 'refused' if refused else 'ok', 'report': dropped['report']}
    run['matches'] = run['result'] == expected
    run['calls'] = [c for c in run['calls'] if c[0] in ('smallest', 'largest')]
    return run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    parser.add_argument('--library', type=Path, default=HERE.parents[1] / 'examples/library')
    args = parser.parse_args()
    verify('baseline.sha256')
    verify('sealed.sha256')
    sys.path.insert(0, str(HERE / 'attempt'))
    import client
    from derived_count import render_derived_count
    results = {}
    for label, render in [('strict', client.render), ('derived', render_derived_count)]:
        rows = {}
        for name, inputs, expected in cases():
            source = render(inputs)
            runs = {}
            with tempfile.TemporaryDirectory() as tmp:
                folder = Path(tmp)
                for provider in ['heap', 'selection']:
                    prepare(folder, args.library, provider)
                    run = exercise(args.cli.resolve(), folder, inputs, source)
                    runs[provider] = summarize(inputs, expected, run)
            rows[name] = runs
        results[label] = rows
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
