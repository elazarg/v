"""Compare linked, contract and exit-refined proofs of the same intake calls."""

import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from harness import DIRECT, LIBRARY
from score import cases, evaluate, verify

REFINEMENT = 'on Full grant <= capacity + width + 10, extra_cells <= 0;'


def compare(cli):
    for file in ('task.sha256', 'protocol.sha256', 'scorer.sha256', 'submission.sha256'):
        verify(file)
    baseline = json.loads((HERE / 'results.json').read_text())
    fixtures = cases()
    source = (HERE / 'client.vlib').read_text()
    original = 'call prepareCapture('
    count = source.count(original)
    if not count:
        raise ValueError('no provider calls found')
    modular = source.replace(original, 'call contract prepareCapture(')
    report = {'provider_calls': count, 'extra_clause': REFINEMENT}
    implementations = {'direct': DIRECT,
                       'tickets': (LIBRARY / 'variable-retry.vlib').read_text()}
    for name, implementation in implementations.items():
        linked = baseline[name]['frozen']
        report[name] = {'linked': linked['contracts']}
        for mode in ('contract', 'refined'):
            with tempfile.TemporaryDirectory() as tmp:
                folder = Path(tmp)
                text = modular
                if mode == 'refined':
                    # Keep the sealed provider files and loader untouched.
                    text = text.replace('"space.vlib"', '"refined.vlib"')
                    (folder / 'refined.vlib').write_text(implementation.replace(
                        '  on Ready spare', f'  {REFINEMENT}\n  on Ready spare'))
                (folder / 'client.vlib').write_text(text)
                result = evaluate(cli, name, fixtures, folder)
            if result.get('all_observations') != len(fixtures):
                raise ValueError((name, mode, result))
            if result['cases'] != linked['cases']:
                raise ValueError(f'{name} changed observations or receipts')
            if result['contracts'] != report.setdefault(mode, result['contracts']):
                raise ValueError('different client bounds under provider substitution')
            report[name][mode + '_identical_receipts'] = sum(len(c['calls']) for c in result['cases'])
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    print(json.dumps(compare(parser.parse_args().cli.resolve()), indent=2, sort_keys=True))
