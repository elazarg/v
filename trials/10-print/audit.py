"""Independent checks of opening credit, exact acceptance and a one-credit deficit."""
import json
import re
import shutil
import sys
import tempfile
from pathlib import Path

from score import CASES, ROOT, fields, observe, program, run, solve


def checked(cli, mode, path):
    lines, error = run(cli, mode, path)
    if error:
        raise ValueError(error)
    return lines


def audit(cli, source, provider):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'budget.v'
        shutil.copyfile(source, path.parent / 'client.vlib')
        shutil.copy(ROOT / provider / 'gate.vlib', path.parent)
        rows = {}
        for case in CASES:
            path.write_text(program(case)[0])
            quote = checked(cli, 'funding', path)[0]
            credit = int(re.search(r'minimum-initial=(\d+)', quote)[1])
            path.write_text(program(case, credit)[0])
            lines = checked(cli, 'trace', path)
            if observe(lines, len(case['calls'])) != solve(case):
                raise ValueError(f"wrong answer at minimum draw in {case['id']}")
            total = fields(lines[-1])
            if total['work'] + total['free'] != credit:
                raise ValueError(lines[-1])
            path.write_text(program(case, credit-1)[0])
            _, denial = run(cli, 'check', path)
            if not denial or 'free steps' not in denial:
                raise ValueError(f"unexpected deficit result {denial!r} in {case['id']}")
            rows[case['id']] = dict(credit=credit, work=total['work'], free=total['free'],
                                    deficit=denial.splitlines()[0])
        return rows


def main():
    cli = Path(sys.argv[1]).resolve()
    source = ROOT / 'attempt/client.vlib'
    report = {p: audit(cli, source, p) for p in 'AB'}
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
