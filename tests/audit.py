#!/usr/bin/env -S python3 -B
"""Check exit-sensitive product flows and replay the audit with both providers."""

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from focus import exit_prices, require_cheaper
from loan import check_array, check_summary, fixture, receipt, reject, total
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, PROVIDERS, ROOT, invoke, require

sys.path.insert(0, str(ROOT / 'trials/03-parcel-audit'))
from development import cases
sys.path.pop(0)


def check_example(cli, path, provider):
    source = (LIBRARY / 'audit.v').read_text()
    ready = 1077 if provider == 'heap.vlib' else 1028
    for short in (False, True):
        changed = source
        if short:
            changed = changed.replace('  word count', '  pop report;\n  word count')
            changed = changed.replace('Short {}', 'Short { first {} }')
        path.write_text(changed)
        checked = check_summary(cli, path, cells=21, frames=4)
        if not short:
            # The price uses input cells minus one, excluding the pool's count word.
            capacity = 4 + 8 + 2 - 1
            prices = exit_prices(checked, 'audit', capacity=capacity, count=3, tolerance=10)
            for tag in ('Short', 'HighFull'):
                require_cheaper(prices, f'Audit.{tag}', 'Audit.Ready')
            # The first refusal spends ten on the sample. The second
            # refusal can debit the first selector but must refund the second.
            require(prices['Audit.LowFull'][1] == 10, prices)
            require(prices['Audit.HighFull'][1] <= 77*capacity*capacity + 113*capacity + 22, prices)
        upper = 9204 if short else 9487
        require(f'pool work<={upper} host=0 free>={9487 - upper} ' in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()
        need, spent = (9161, ready - 285) if short else (9446, ready)
        receipt(lines, 'audit', need=need, spent=spent, returned=need-spent, cells=21, reads=1)
        unpack = 3 if short else 2
        receipt(lines, 'unpackAudit', need=unpack, spent=unpack, returned=0, cells=21)
        check_array(lines, 'drop report ', [91] if short else [2, 23], 2)
        total(lines, free=need-spent + 9487-upper, work=upper-need+spent)

    # Early refusals still gate entry on the public grant. With no pairs,
    # both selector grants are reserved even though neither allocates.
    for changed, peak, need, spent, upper, report in (
        (source.replace('cells 21', 'cells 15'), 15, 4575, 10, 51, [91, 42]),
        (source.replace('cells 21', 'cells 18'), 18, 9151,
         395 if provider == 'heap.vlib' else 377, 4627, [91, 42]),
        (source.replace('min(3,', 'min(0,'), 15, 9179, 41, 9220, [0, 0]),
    ):
        path.write_text(changed)
        checked = check_summary(cli, path, cells=peak, frames=4)
        require(f'pool work<={upper} ' in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'audit', need=need, spent=spent, returned=need-spent, cells=peak, reads=1)
        check_array(lines, 'drop report ', report, 2)
        # 33 setup steps and one live count read precede entry.
        path.write_text(changed.replace('9487', str(33 + need)))
        reject(cli, path, f'need {need + 1} free steps, only {need} guaranteed')

    for changed, message in (
        (source.replace('frames 4', 'frames 3'), 'dispatch needs 4 frames, capacity 3'),
        (source.replace('9487', '9486'), 'need 1 free steps, only 0 guaranteed'),
        (source.replace('9487', '9479'), 'need 9447 free steps, only 9446 guaranteed'),
    ):
        path.write_text(changed)
        reject(cli, path, message)


def check_case(cli, path, inputs, expected, budget):
    weights = inputs['weights']
    n = len(weights)
    count = min(inputs['k'], n // 2)
    space = inputs['free_cells']
    low = sorted(weights)[:count] if space >= count else []
    high = sorted(weights, reverse=True)[:count] if space >= 2*count else []
    tag = 'Ready' if expected['status'] == 'ok' else 'HighFull' if low else 'LowFull'
    # Charge a single extra focus on the expected tag to observe the exit.
    # Load weights at exact capacity so each fixture retains its original spare space.
    loader = setup = ''
    if weights:
        emitted = ' '.join(f'emit weights {w};' for w in weights)
        loader = f'''fn load(mut array weights, array once, array empty) steps infer {{
          for x in once, y in empty prefer 1 as item {{ {emitted} }}
        }}'''
        setup = '''array once; array empty; push once 0;
          call load(weights, once, empty); drop empty; drop once;'''
    start, end = inputs['initial_report']
    declarations = '''use "audit.vlib";
      own fn unpack(Audit) returns ((array, (array, array)), array) {
        match { Ready {} Short {} LowFull {} HighFull {} }
      }
    '''.replace(tag + ' {}', tag + ' { first {} }') + loader
    body = f'''array weights; {setup}
      array report; push report {start}; push report {end};
      word count = min({inputs['k']}, len(weights) / 2);
      array low; array high;
      let result = call audit((low, weights), (high, report), word count, {inputs['tolerance']});
      let ((report, (low, high)), weights) = call unpack(result);
      drop report; drop weights; drop low; drop high; drop count;'''
    steps = budget or 2*(77*n*n + 113*n + 7) + 128*(n+1)
    fixture(path, declarations, body, steps=steps, cells=n+7+space, frames=4)
    peak = n + 7 + len(low) + len(high)
    checked = check_summary(cli, path, cells=peak, frames=4)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'unpack', need=3, spent=3, returned=0, cells=peak)
    for name, data in (('report', expected['report']), ('weights', weights),
                       ('low', low), ('high', high)):
        check_array(lines, f'drop {name} ', data, len(data))
    event, ledger = trace_event(lines, 'call audit(')
    charge = fields(event)
    require(charge['spent'] + charge['returned'] == charge['need'], event)
    require(fields(ledger)['work'] == 1 + charge['spent'], ledger)
    total_work = sum(fields(line.split(' | ')[1])['work'] for line in lines[:-1])
    total(lines, free=steps-total_work, work=total_work)
    return (charge['need'], *(line for line in checked.splitlines()
                              if line.startswith(('own ', '  ', 'pool '))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        path = folder / 'audit.v'
        for name in (*PROVIDERS, 'descent.vlib', 'parcel-report.vlib', 'audit.vlib'):
            shutil.copyfile(LIBRARY / name, folder / name)
        contract = (LIBRARY / 'shortlist.vlib').read_text()
        summaries = {}
        for provider in PROVIDERS:
            (folder / 'shortlist.vlib').write_text(contract.replace('heap.vlib', provider))
            check_example(cli, path, provider)
            for name, inputs, expected, budget in cases():
                summary = check_case(cli, path, inputs, expected, budget)
                require(summaries.setdefault(name, summary) == summary,
                        f'{name} changed public preflight with {provider}')
    print(f'Owned audit passed all four exits and {len(summaries)} cases per provider.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
