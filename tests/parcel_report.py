#!/usr/bin/env -S python3 -B
"""Check an owned parcel report with both shortlist providers."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from loan import check_array, check_summary, receipt, reject, total
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, PROVIDERS, ROOT, invoke, require


WEIGHTS = [30, 4, 18, 4, 10, 21, 12]
LOW = [4, 4, 10]
HIGH = [30, 21, 18]
REPORT = [2, 23, 202]
CELLS = 23
STEPS = 9492


def check_report(cli, path, source, selector_work, *, short):
    expected = [91] if short else REPORT
    # Keep four allocated slots, but leave only one initialized report field.
    if short:
        source = source.replace('  word count', '  pop report;\n  pop report;\n  word count')
        source = source.replace('  read report 1;\n', '')
    path.write_text(source)
    checked = check_summary(cli, path, cells=CELLS, frames=3)
    require('commit first 2 of report on short unchanged' in checked, checked)
    require('if len(report) < 2 then 2 else' in checked, checked)
    upper = STEPS - 284 if short else STEPS
    require(f'pool work<={upper} host=0 free>={STEPS - upper} ' in checked, checked)

    lines = invoke(cli, 'trace', path).splitlines()
    for name, destination, words, spent in (
        ('smallest', 'low', LOW, selector_work[0]),
        ('largest', 'high', HIGH, selector_work[1]),
    ):
        prefix = f'call {name}({destination}, weights, 3) -> ok '
        check_array(lines, prefix, words, 3)
        event, ledger = trace_event(lines, prefix)
        require(fields(event)['reserved'] == 4571 and fields(event)['spent'] == spent
                and fields(event)['returned'] == 4571 - spent, event)
        require(fields(ledger)['work'] == spent + 2, ledger)

    # Two owned dispatches, borrow and its operand, then a match.
    audit_work = (2 if short else 287) + 5
    receipt(lines, 'auditParcels', need=audit_work, spent=audit_work, returned=0,
            cells=CELLS, reads=1)
    for name, words, capacity in (('report', expected, 4), ('weights', WEIGHTS, 7),
                                  ('low', LOW, 3), ('high', HIGH, 3)):
        check_array(lines, f'drop {name} ', words, capacity)
    work = sum(selector_work) + audit_work + (59 if short else 58)
    total(lines, free=STEPS - work, work=work)
    return tuple(line for line in checked.splitlines() if line.startswith(
        ('smallest(', 'largest(', 'audit_scan(', 'own ', '  ', 'pool ')))


def gate_fixture(path, *, short, draw, frames):
    # Count the selected tag by charging two extra steps in the short arm.
    pops = '  pop report;\n  pop report;\n' if short else ''
    path.write_text(f'''pool steps {draw + 4} cells 17 slots 0 frames {frames} {{
  use "parcel-report.vlib";

  own fn release(array) returns array {{}}
  own fn verify(array, (array, array), word tolerance) returns (array, (array, array)) {{
    call summarize(tolerance);
    match {{ ok {{}} short {{ first {{ call release(); }} }} }}
  }}

  draw {draw};
  array report;
  push report 91;
  push report 42;
  push report 202;
{pops}  array low;
  push low 4;
  push low 4;
  push low 10;
  array high;
  push high 30;
  push high 21;
  push high 18;
  word tolerance = 10;
  let (report, (low, high)) = call verify(report, (low, high), word tolerance);
  draw 4;
  drop report;
  drop low;
  drop high;
  drop tolerance;
}}
''')


def check_gates(cli, path):
    for short, setup, spent, report in ((False, 32, 292, REPORT), (True, 34, 9, [91])):
        draw = setup + spent + 1
        gate_fixture(path, short=short, draw=draw, frames=3)
        checked = check_summary(cli, path, cells=17, frames=3)
        require(f'pool work<={draw + 4} host=0 free>=0 ' in checked, checked)

        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'verify', need=spent, spent=spent, returned=0, cells=16, reads=1)
        check_array(lines, 'drop report ', report, 4)
        check_array(lines, 'drop low ', LOW, 4)
        check_array(lines, 'drop high ', HIGH, 4)
        total(lines, free=0, work=draw + 4)

        gate_fixture(path, short=short, draw=draw - 1, frames=3)
        reject(cli, path, f'need {spent + 1} free steps, only {spent} guaranteed')
        gate_fixture(path, short=short, draw=draw, frames=2)
        reject(cli, path, 'dispatch needs 3 frames, capacity 2')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    source = (LIBRARY / 'parcel-report.v').read_text()
    contract = (LIBRARY / 'shortlist.vlib').read_text()
    summaries = []

    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for name in (*PROVIDERS, 'descent.vlib', 'parcel-report.vlib'):
            shutil.copyfile(LIBRARY / name, folder / name)
        path = folder / 'parcel-report.v'
        interface = folder / 'shortlist.vlib'
        for provider, work in zip(PROVIDERS, ((380, 393), (362, 362))):
            interface.write_text(contract.replace('"heap.vlib"', f'"{provider}"'))
            summaries.append(tuple(check_report(cli, path, source, work, short=short)
                                   for short in (False, True)))
        check_gates(cli, path)

    require(summaries[0] == summaries[1], 'public preflight changed after switching providers')
    print('Owned parcel report checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
