"""Development control with a different input layout. Keep the sealed scorer intact."""
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from score import ROOT, measure, oracle, program, run, fields, verify


def loaded_cells(cli, folder, data):
    (folder / 'trial.v').write_text(program(data, []))
    trace = run(cli, folder, 'trace', 'trial.v')
    first = next(i for i, line in enumerate(trace) if line.startswith('call '))
    return fields(trace[first - 1].split(' | ')[1])['cells']


def replay(cli, folder):
    verify('task.sha256')
    shutil.copyfile(HERE / 'session.vlib', folder / 'session.vlib')
    contracts = run(cli, folder, 'check', 'session.vlib')
    overhead = {}
    for n in range(33):
        ordinary = loaded_cells(cli, folder, [0] * n)
        augmented = loaded_cells(cli, folder, [0] * (n + 2))
        overhead[n] = augmented - ordinary

    rows = []
    for case in json.loads((ROOT / 'hidden/cases.json').read_text()):
        data, args = case['data'], case['args']
        if oracle(data, args) != case['output']:
            raise ValueError(case['id'])
        for stop in range(len(args) + 1):
            prefix = args[:stop]
            expected = [0, 0] + oracle(data, prefix)
            result = measure(cli, folder, [0, 0] + data, prefix, expected)
            if not all(result[key] for key in ('correct', 'cleaned', 'within_limits')):
                raise ValueError((case['id'], stop, result))
            rows.append((case['id'], stop == len(args), len(data), result))
    excess = [name for name, full, n, r in rows
              if full and overhead[n] + r['extra_cells'] > 16]
    return dict(layout='two leading state words', contracts=contracts,
                fixture_endpoints=sum(full for _, full, _, _ in rows),
                prefixes_including_endpoints=len(rows),
                max_observed_grant={key: max(r['max_need'].get(key, 0) for _, _, _, r in rows)
                                    for key in ('openSession', 'tick', 'closeSession')},
                additional_loaded_cells_by_length=list(overhead.values()),
                over_original_space_budget=excess)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(sys.argv[1]).resolve(), Path(tmp)), indent=2))
