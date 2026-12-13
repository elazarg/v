"""After scoring, compare two command histories with identical immediate observations."""
from pathlib import Path
import json
import shutil
import sys
import tempfile
sys.dont_write_bytecode = True
from score import ROOT, measure, oracle, verify


def contrast(cli, tickets):
    verify('submission.sha256')
    result = {}
    for name, source in [('primary', 'session.vlib'), ('comparison', 'with-walk/session.vlib')]:
        file = ROOT / 'attempt' / source
        if not file.exists():
            continue
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            shutil.copyfile(file, folder / 'session.vlib')
            shutil.copyfile(tickets, folder / 'tickets.vlib')
            rows = []
            for args in ([9], [10], [9, 6], [10, 6]):
                data = [9, 6]
                expected = oracle(data, args)
                try:
                    row = measure(cli, folder, data, args, expected)
                except ValueError as exc:
                    row = dict(error=str(exc))
                rows.append(dict(data=data, args=args, expected=expected, **row))
            result[name] = rows
    return result


if __name__ == '__main__':
    print(json.dumps(contrast(Path(sys.argv[1]).resolve(), Path('examples/library/tickets.vlib')),
                     indent=2, sort_keys=True))
