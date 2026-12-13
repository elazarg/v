#!/usr/bin/env -S python3 -B
"""Check how capacity placement affects an otherwise identical continuation."""

import argparse
from pathlib import Path
import shutil
import tempfile

from loan import check_array, reject
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


def check_order(cli, path, first):
    example = LIBRARY / f'settlement-{first}.v'
    source = example.read_text()
    # Stop before the distinguishing continuation to inspect both owners.
    path.write_text(source[:source.index('  let pendingA')] + '  drop a; drop b;\n}\n')
    before = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(before, 'call settle(')
    require(fields(event) == dict(need=6, spent=7, returned=2, held=0), event)
    require(fields(ledger) == dict(work=7, host=0, free=76, held=0, cells=6, slots=0, burned=0),
            ledger)
    for who, value in [('a', 9), ('b', 2)]:
        check_array(before, f'drop {who} ', [value], 3 if first == who else 1)

    after = invoke(cli, 'trace', example).splitlines()
    require(before[:-3] == after[:len(before)-3], 'continuation changed the prefix')
    event, _ = trace_event(after, 'call begin(a, 2) -> pendingA ')
    require(fields(event)['held'] == (3 if first == 'a' else 0), event)
    check_array(after, 'drop a ', [9, 8, 8] if first == 'a' else [9], 3 if first == 'a' else 1)
    # Release the other enlarged allocation before retrying. Both orders now fit.
    path.write_text(source.replace('  drop b;\n', '').replace('  let pendingA', '  drop b;\n  let pendingA'))
    released = invoke(cli, 'trace', path).splitlines()
    check_array(released, 'drop a ', [9, 8, 8], 3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'program.v'
        for lib in ('exchange.vlib', 'tickets.vlib'):
            shutil.copyfile(LIBRARY / lib, path.parent / lib)
        for first in ('a', 'b'):
            check_order(cli, path, first)
        example = LIBRARY / 'settlement.v'
        lines = invoke(cli, 'trace', example).splitlines()
        event, _ = trace_event(lines, 'call settle(')
        require(fields(event) == dict(need=9, spent=77, returned=0, held=0), event)
        path.write_text(example.read_text().replace('draw 89;', 'draw 88;'))
        reject(cli, path, 'need 9 free steps, only 8 guaranteed')
    print('Settlement and per-owner capacity checks passed.')


if __name__ == '__main__':
    main()
