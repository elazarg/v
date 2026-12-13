"""Replay the parcel audit with one V client and both shortlist providers."""

import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import score


HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[1] / 'examples/library'
PROVIDERS = ('heap', 'selection')
SELECTORS = ('smallest', 'largest')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def render(template, inputs, budget=None):
    """Bind fixture data and the pool header to the same audit program."""
    n = len(inputs['weights'])
    grant = 77 * n * n + 113 * n + 7
    steps = budget if budget is not None else 2 * (grant + 1) + 128 * (n + 1)
    # Array headers, two report words, status and count take eight cells in
    # addition to the weights. Preserve the entire fixture's free capacity.
    cells = n + 8 + inputs['free_cells']
    over_limit, total_excess = inputs['initial_report']
    bindings = [
        (r'^pool steps \d+ cells \d+', f'pool steps {steps} cells {cells}', 1),
        (r'^  draw \d+;', f'  draw {steps};', 1),
        (r'(?:^      emit weights \d+;\n)+',
         ''.join(f'      emit weights {word};\n' for word in inputs['weights']), 1),
        (r'^  push report \d+;\n  push report \d+;',
         f'  push report {over_limit};\n  push report {total_excess};', 1),
        (r'min\(\d+, len\(weights\) / 2\)', f'min({inputs["k"]}, len(weights) / 2)', 2),
        (r'call audit_scan\(report, low, high, \d+\);',
         f'call audit_scan(report, low, high, {inputs["tolerance"]});', 1),
    ]
    for pattern, replacement, expected in bindings:
        template, count = re.subn(pattern, replacement, template, flags=re.MULTILINE)
        require(count == expected, f'unexpected binding count for {pattern}: {count}')
    return template


def cases():
    for name, inputs, expected in score.cases():
        yield name, inputs, expected, None
    failing = json.loads((HERE / 'attempt/failing_fixture.json').read_text())
    yield 'failing_fixture', failing['input'], failing['expected'], None

    word_max = (1 << 32) - 1
    inputs = dict(weights=[0, word_max], k=0, tolerance=0, free_cells=0, initial_report=[8, 9])
    yield 'zero_pairs_no_space', inputs, dict(status='ok', report=[0, 0]), None
    yield ('positive_pairs_no_space', dict(inputs, k=word_max),
           dict(status='refused', report=inputs['initial_report']), None)
    yield ('huge_budget_and_space', dict(inputs, k=word_max, free_cells=1 << 80),
           dict(status='ok', report=[1, word_max]), 1 << 80)


def check_trace(trace, limits, steps):
    events = []
    calls = []
    work = peak = slots = 0
    for line in trace.splitlines():
        if line.startswith('total '):
            total = score.fields(line)
            break
        event, ledger = line.split(' | ')
        state = score.fields(ledger)
        events.append(event)
        work += state['work']
        peak = max(peak, state['cells'], state.get('during', 0))
        slots = max(slots, state['slots'])
        if event.startswith('call '):
            name = event[5:].split('(', 1)[0]
            status = event.split(' -> ', 1)[1].split()[0]
            charge = score.fields(event)
            reads = int(name in SELECTORS)
            require(charge.get('reads', 0) == reads, f'incorrect word reads for {name}')
            reserved, spent, returned = (charge[key] for key in ('reserved', 'spent', 'returned'))
            require(reserved == spent + returned and state['work'] == 1 + reads + spent,
                    f'call accounting mismatch for {name}')
            calls.append([name, status, reserved, spent, returned])
    else:
        raise ValueError('missing final balance')
    require(total['host'] + total['free'] + work + total['burned'] == steps and
            work == total['work'] and work <= limits['work'], 'pool work accounting mismatch')
    require(peak == limits['cells'] and slots == limits['slots'] == 0 and
            state['cells'] == state['held'] == 0, 'pool storage accounting mismatch')
    return {'limits': limits, 'work': work, 'calls': calls, 'events': events}


def check_audit(inputs, expected, run):
    require(score.assess_selection(inputs, run), 'unexpected selector sequence, output or charge')
    n = len(inputs['weights'])
    pairs = min(inputs['k'], n // 2)
    selectors = score.calls_expected(inputs)
    completed = pairs > 0 and expected['status'] == 'ok'
    call_sequence = [('load_parcels', 'ok'), *selectors]
    if completed:
        call_sequence.append(('audit_scan', 'ok'))
        require(run['calls'][-1][2] <= 128 * (pairs + 1), 'audit scan reservation exceeds its bound')
    require([(name, status) for name, status, *_ in run['calls']] == call_sequence,
            'unexpected audit call sequence')

    events = run.pop('events')
    arrays = {event.split()[1]: event for event in events
              if event.startswith('drop ') and 'words=' in event}
    load, = [event for event in events if event.startswith('call load_parcels(')]
    require(score.words(load) == score.words(arrays['weights']) == inputs['weights'] and
            score.fields(load)['capacity'] == score.fields(arrays['weights'])['capacity'] == n,
            'original weights or their allocation changed')
    status, = [event for event in events if event.startswith('drop status ')]
    status_word = score.fields(status)['value']
    report = score.words(arrays['report'])
    require(status_word == int(expected['status'] == 'refused') and report == expected['report'],
            f'unexpected audit result: status word {status_word}, report {report}')
    require(score.fields(arrays['report'])['capacity'] == 2 and
            [event.split(' length=', 1)[0] for event in events if event.startswith('read report ')] ==
            [f'read report {i} -> {word}' for i, word in enumerate(report)],
            'unexpected report fields or allocation')
    if completed:
        scan, = [event for event in events if event.startswith('call audit_scan(')]
        require(score.words(scan) == report and score.fields(scan)['capacity'] == 2,
                'audit scan did not commit both report fields in place')
    selected = pairs * sum(status == 'ok' for _, status in selectors)
    expected_peak = n + 8 + selected if pairs else n + 5
    require(run['limits']['cells'] == expected_peak and run['limits']['frames'] == (3 if pairs else 1),
            'unexpected peak cells or frames')
    run.update(result=dict(status=expected['status'], report=report),
               status_word=status_word, preserved=True, scans=int(completed))


def exercise(cli, path, source, inputs, expected):
    path.write_text(source)
    checked = score.invoke(cli, 'check', path)
    require(checked.returncode == 0, checked.stderr.strip().replace(str(path.parent), '<dir>'))
    public = [line for line in checked.stdout.splitlines()
              if line.startswith(('smallest(', 'largest(', 'audit_scan(', 'pool '))]
    require(len(public) == 4 and public[-1].startswith('pool '), 'missing public resource summary')
    limits = score.fields(public[-1])
    trace = score.invoke(cli, 'trace', path)
    require(trace.returncode == 0, trace.stderr.strip().replace(str(path.parent), '<dir>'))
    steps = int(source.split()[2])
    run = check_trace(trace.stdout, limits, steps)
    check_audit(inputs, expected, run)

    narrow = re.sub(r'frames \d+', f'frames {limits["frames"] - 1}', source, count=1)
    path.write_text(narrow)
    rejected = score.invoke(cli, 'check', path)
    require(rejected.returncode == 1 and 'frames' in rejected.stderr,
            'expected rejection with one fewer frame')
    run['frame_boundary'] = True
    return run, public


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    parser.add_argument('--library', type=Path, default=LIBRARY)
    args = parser.parse_args()
    cli = args.cli.resolve()
    for manifest in ('baseline.sha256', 'sealed.sha256', 'first-result.sha256'):
        score.verify(manifest)

    template = (args.library / 'parcel.v').read_text()
    report = {}
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        paths = {}
        for provider in PROVIDERS:
            library = folder / provider
            library.mkdir()
            score.prepare(library, args.library, provider)
            paths[provider] = library / 'parcel.v'
        for name, inputs, expected, budget in cases():
            source = render(template, inputs, budget)
            runs = {}
            summaries = {}
            for provider in PROVIDERS:
                try:
                    runs[provider], summaries[provider] = exercise(
                        cli, paths[provider], source, inputs, expected)
                except ValueError as failure:
                    raise SystemExit(f'{name} ({provider}): {failure}') from failure
            require(summaries['heap'] == summaries['selection'], f'{name}: public resource limits differ')
            report[name] = runs
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
