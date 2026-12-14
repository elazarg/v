"""Compare the shorter queue client across two correct providers and a faulty one."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from audit import audit
from score import CASES, ROOT, evaluate


def replace(cli, path):
    return subprocess.check_output(
        [cli, 'check', path, '--against', ROOT / 'A/gate.vlib', 'stage'], text=True
    ).strip()


def control(cli, client):
    # Keep the public signature and all array edits. Corrupt only the returned word.
    original = (ROOT / 'A/gate.vlib').read_text()
    assert original.count('return stagePosition;') == 1
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'gate.vlib'
        path.write_text(original.replace('return stagePosition;', 'return 0;'))
        comparison = replace(cli, path)
        result = evaluate(cli, client, path.parent, CASES)
    assert result['interface'] and result['proof']
    wrong = []
    for name, row in result['rows'].items():
        assert row['balanced']
        if not row['correct']:
            wrong.append(name)
    assert wrong
    return dict(comparison=comparison, proof=result['proof'], wrong=wrong,
                passed=result['passed'], prefixes=result['prefixes'])


def main(cli):
    client = ROOT / 'development/client.vlib'
    result = {}
    for provider in 'AB':
        comparison = replace(cli, ROOT / provider / 'gate.vlib')
        report = evaluate(cli, client, provider, CASES)
        assert report['interface'] and report['proof']
        assert report['passed'] == len(CASES)
        assert report['prefixes'] == sum(len(case['calls']) for case in CASES)
        result[provider] = dict(comparison=comparison, **report,
                                funding=audit(cli, client, provider))
    assert result['A']['summary'] == result['B']['summary']
    assert all(row['credit'] == result['B']['funding'][name]['credit']
               for name, row in result['A']['funding'].items())
    result['control'] = control(cli, client)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
