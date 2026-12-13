"""Evaluate the sealed submission or the optimized search library on the frozen cases."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import tempfile

from meter import measure, check_boundaries

HERE = Path(__file__).resolve().parent
OPS = {
    'bisect_left': 'bisect',
    'bisect_right': 'bisect',
    'insort_right': 'bisect',
    'closed_interval_count': 'interval',
    'insert_batch': 'batch',
}

def verify(manifest):
    for line in manifest.read_text().splitlines():
        digest, name = line.split('  ', 1)
        if sha256((manifest.parent / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'changed file {name}')

def render(operation, args, library):
    lines = ['pool steps 1000000 cells 4096 slots 0 frames 16 {',
             f'  use "{library}.vlib";', '  draw 1000000;']
    arguments, arrays = [], []
    for i, arg in enumerate(args):
        if isinstance(arg, list):
            name = f'input{i}'
            arrays.append(name)
            arguments.append(name)
            lines.append(f'  array {name};')
            lines.extend(f'  push {name} {word};' for word in arg)
        else:
            arguments.append(str(arg))
    lines.append(f'  call {operation}({", ".join(arguments)});')
    lines.extend(f'  drop {name};' for name in reversed(arrays))
    return '\n'.join([*lines, '}', ''])

def evaluate(cli, directory, search=False):
    if search:
        libraries = [HERE.parent.parent/'examples/library/search.vlib']
    else:
        libraries = (HERE/'attempt').glob('*.vlib')
    for lib in libraries:
        shutil.copyfile(lib, directory/lib.name)
    cases = json.loads((HERE/'task/hidden.json').read_text())
    result = {}
    for op in OPS:
        result[op] = dict(cases=0, admitted=0, correct=0, measurements=[])
    path = directory/'case.v'
    for i, case in enumerate(cases):
        op = case['operation']
        stats = result[op]
        stats['cases'] += 1
        path.write_text(render(op, case['args'], 'search' if search else OPS[op]))
        try:
            obs = measure(cli, path)
        except ValueError as error:
            stats.setdefault('first_failure', dict(index=i, diagnostic=str(error).replace(str(directory)+'/', '')))
            continue
        stats['admitted'] += 1
        call, = obs.pop('calls')
        if call['status'] != 'ok' or call['name'] != op:
            raise ValueError(f'unexpected call at {i}: {call}')
        if search and op in ('bisect_left', 'bisect_right'):
            n = len(case['args'][0])
            bound = 4 * max(1, n.bit_length()) + 6
            if call['reserved'] != bound or call['spent'] > bound:
                raise ValueError(
                    f'case {i}: {op}({n=}) reserved {call["reserved"]} and '
                    f'spent {call["spent"]}; expected reservation {bound} and work at most {bound}'
                )
        if isinstance(case['expected'], list):
            correct = call['words'] == case['expected'] and 'result' not in call
        else:
            correct = call['result'] == case['expected'] and call['words'] == case['args'][0]
        if correct:
            stats['correct'] += 1
        else:
            stats.setdefault('first_failure', dict(index=i, actual=call, expected=case['expected']))
        stats['measurements'].append(dict(index=i, **obs, **{key: call[key] for key in ('reserved','spent','returned')}))
        if 'rejections' not in stats:
            stats['rejections'] = check_boundaries(cli, path, obs | dict(calls=[call]))
    for stats in result.values():
        records = stats.pop('measurements')
        if records:
            stats['ranges'] = {
                k: [min(row[k] for row in records), max(row[k] for row in records)]
                for k in records[0] if k != 'index'
            }
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    checks = parser.add_mutually_exclusive_group()
    checks.add_argument('--verify-report', action='store_true')
    checks.add_argument('--verify-development', action='store_true')
    checks.add_argument('--verify-reservations', action='store_true')
    checks.add_argument('--search', action='store_true',
                        help='evaluate examples/library/search.vlib against the frozen cases')
    args = parser.parse_args()
    if args.verify_report:
        verify(HERE/'first-result.sha256')
        baseline = json.loads((HERE/'before.json').read_text())
        if sha256(args.cli.read_bytes()).hexdigest() != baseline['cli_sha256']:
            raise SystemExit('Frozen replay requires the original compiler digest.')
    verify(HERE/'task.sha256')
    verify(HERE/'task/SHA256SUMS')
    verify(HERE/'sealed.sha256')
    with tempfile.TemporaryDirectory() as folder:
        report = evaluate(args.cli.resolve(), Path(folder), search=args.search)
    print(json.dumps(report, indent=2))
    if args.search and any(stats['correct'] != stats['cases'] for stats in report.values()):
        raise SystemExit('Optimized search replay failed one or more reference cases.')
    for enabled, filename in [
        (args.verify_report, 'results.json'),
        (args.verify_development, 'development.json'),
        (args.verify_reservations, 'reservations.json'),
    ]:
        if enabled and report != json.loads((HERE/filename).read_text()):
            raise SystemExit(f'Replay differs from {filename}.')


if __name__ == '__main__':
    main()
