"""Replay trial 02 with the two-input merge from the shared library."""
import argparse
from functools import partial
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from types import SimpleNamespace

import score
from attempt import client


HERE = Path(__file__).resolve().parent
COMBINE = HERE.parents[1] / 'examples/library/combine.vlib'
NAMES = client.NAMES
SEALED_RUN = score.run


def render(operation, args, budget=10000000, cells=8192, *, bounded=False):
    source = client.render(operation, args, budget, cells)
    if operation == 'merge':
        return source.replace('frames 2', 'frames 1').replace(
            'use "selection.vlib";', 'use "combine.vlib";'
        ).replace(
            'call take_first(out, left, 4294967295);\n  call merge(out, right);',
            'call merge(out, left, right);',
        )
    if bounded:
        source = source.replace('frames 2', 'frames 3')
    if operation == 'cheapest_quotes':
        return source.replace(
            'use "selection.vlib";',
            'use "selectors.vlib";\n  use "combine.vlib";',
        ).replace(
            'call take_first(merged, low1, 4294967295);\n  call merge(merged, low2);',
            'call merge(merged, low1, low2);',
        )
    return source.replace('use "selection.vlib";', 'use "selectors.vlib";')


def install_libraries(folder, guards, bounded, *, heap=False):
    shutil.copyfile(COMBINE, folder / 'combine.vlib')
    if heap:
        shutil.copyfile(COMBINE.with_name('heap.vlib'), folder / 'selectors.vlib')
        shutil.copyfile(COMBINE.with_name('descent.vlib'), folder / 'descent.vlib')
        return
    if bounded:
        shutil.copyfile(COMBINE.with_name('selection.vlib'), folder / 'selectors.vlib')
        return
    if guards:
        shutil.copyfile(HERE / 'guarded.vlib', folder / 'selectors.vlib')
        return
    library = (HERE / 'attempt/selection.vlib').read_text()
    # Remove the obsolete declaration so the client's imports define merge once.
    selectors, count = re.subn(
        r'^// Merge one run[^\n]*\n//[^\n]*\nfn merge\(.*?^}\n\n',
        '', library, flags=re.MULTILINE | re.DOTALL,
    )
    if count != 1:
        raise ValueError('expected one sealed merge declaration')
    (folder / 'selectors.vlib').write_text(selectors)


def run(cli, folder, operation, args, short=False, *, bounded=False):
    words, observations = SEALED_RUN(
        cli, folder, operation, args, short and operation != 'merge' and not bounded,
    )
    if operation == 'merge':
        if observations['frames'] != 1:
            raise ValueError('expected one merge frame')
        if observations['output_capacity'] != observations['output_length']:
            raise ValueError('expected an exact merge output allocation')
    elif bounded and short:
        selector_admission(cli, folder, operation)
    return words, observations


def invoke(cli, path, action, program):
    path.write_text(program)
    return subprocess.run([cli, action, path], capture_output=True, text=True, timeout=30)


def first_call_grant(invoke, source):
    trace = invoke('trace', source)
    if trace.returncode:
        raise ValueError(trace.stderr)
    prefix = 0
    for line in trace.stdout.splitlines():
        command, ledger = line.split(' | ')
        if command.startswith('call '):
            return prefix + score.fields(command)['reserved'] + 1
        prefix += score.fields(ledger)['work']
    raise ValueError('expected call in trace')


def require_rejection(invoke, source, diagnostic):
    rejected = invoke('check', source)
    if rejected.returncode != 1 or diagnostic not in rejected.stderr:
        raise ValueError(f'expected preflight rejection for insufficient {diagnostic}')


def selector_admission(cli, folder, operation):
    check = partial(invoke, cli, folder / 'selector-admission.v')
    args = [1, [3, 1]]
    if operation == 'cheapest_quotes':
        args.append([2, 0])
    source = render(operation, args, bounded=True)
    minimum_call_grant = first_call_grant(check, source)
    require_rejection(check, source.replace('draw 10000000;', f'draw {minimum_call_grant - 1};'),
                      'free steps')
    require_rejection(check, source.replace('frames 3', 'frames 2'), 'frames')


def merge_admission(cli, folder):
    check = partial(invoke, cli, folder / 'merge-admission.v')
    source = render('merge', [[0, 3, 3], [1, 3, 8]])
    minimum_call_grant = first_call_grant(check, source)
    # Fund the three drops separately from the grant that admits the merge.
    probe = source.replace('  drop out;', '  draw 3;\n  drop out;')
    exact_grant = f'draw {minimum_call_grant};'
    checked = check('check', probe.replace('draw 10000000;', exact_grant))
    if checked.returncode:
        raise ValueError(checked.stderr)
    require_rejection(check, probe.replace('draw 10000000;', f'draw {minimum_call_grant - 1};'),
                      'free steps')
    require_rejection(check, source.replace('frames 1', 'frames 0'), 'frames')
    return dict(call_grant=minimum_call_grant, frames=1)


def merge_scaling(cli, folder):
    scaling = {}
    for n in [0, 8, 16, 32, 64, 128]:
        scaling[n] = {}
        for label, left, right in [
            ('empty_left', [], list(range(n))),
            ('skewed', [0], list(range(1, n + 1))),
            ('interleaved', list(range(0, 2 * n, 2)), list(range(1, 2 * n, 2))),
        ]:
            _, observations = run(cli, folder, 'merge', [left, right])
            scaling[n][label] = [observations[key] for key in (
                'charged_calls', 'quoted_calls', 'output_capacity',
            )]
    return scaling


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    selectors = parser.add_mutually_exclusive_group()
    selectors.add_argument('--guards', action='store_true', help='use the early-return selectors')
    selectors.add_argument('--bounded', action='store_true', help='use the bounded selectors')
    selectors.add_argument('--heap', action='store_true', help='use the bounded heap selectors')
    args = parser.parse_args()
    cli = args.cli.resolve()
    for manifest in ['task.sha256', 'task/SHA256SUMS', 'sealed.sha256', 'first-result.sha256']:
        score.verify(HERE / manifest)

    # Supply the development fixture binder and admission checks to the frozen evaluator.
    bounded = args.bounded or args.heap
    score.client = SimpleNamespace(NAMES=NAMES, render=partial(render, bounded=bounded))
    score.run = partial(run, bounded=bounded)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        install_libraries(folder, args.guards, args.bounded, heap=args.heap)
        report = score.evaluate(cli, folder)
        report['merge_admission'] = merge_admission(cli, folder)
        report['merge_scaling'] = merge_scaling(cli, folder)
    print(json.dumps(report, indent=2))
    if any(stats['matched'] != stats['cases'] for stats in report['operations'].values()):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
