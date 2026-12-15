#!/usr/bin/env -S python3 -B
"""Replay parcel audits and check their private allocation with both providers."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from audit import cases
from loan import check_array, check_summary, fixture, receipt, reject, total
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, PROVIDERS, ROOT, invoke, require


TAGS = ('Ready', 'Short', 'LowFull', 'HighFull')
WEIGHTS = [30, 4, 18, 4, 10, 21, 12]
REPORT = [91, 42]
WORD_MAX = (1 << 32) - 1


def load_array(name, words, capacity):
    # Allocate the exact capacity before populating the array. Incremental
    # growth could need more cells than the audit itself.
    lines = [f'  array {name};']
    if capacity:
        lines.append(f'  let {name} = call seed({name}, {capacity});')
    lines.extend(f'  write {name} {i} {word};' for i, word in enumerate(words))
    lines.extend(f'  pop {name};' for _ in range(capacity - len(words)))
    return lines


def program(weights, report, capacity, k, tolerance, tag, *, cells, steps, frames,
            deferred=0):
    # Focus only the expected arm, so the unpack receipt proves which tag ran.
    arms = ' '.join(f'{name} {{ first {{}} }}' if name == tag else f'{name} {{}}'
                    for name in TAGS)
    return '\n'.join([
        f'pool steps {steps} cells {cells} slots 0 frames {frames} {{',
        '  use "parcel-audit.vlib";',
        '  use "tickets.vlib";',
        '  own fn seed(array, word size) returns array {',
        '    call begin(size);',
        '    match { Ready { call commit(0); } Refused {} }',
        '  }',
        '  own fn unpack(ParcelAudit) returns (array, array) {',
        f'    match {{ {arms} }}',
        '  }',
        f'  draw {steps - deferred};',
        *load_array('weights', weights, len(weights)),
        *load_array('report', report, capacity),
        f'  let result = call auditWeights(weights, report, {k}, {tolerance});',
        *([f'  draw {deferred};'] if deferred else []),
        '  let (weights, report) = call unpack(result);',
        '  drop weights; drop report;',
        '}',
    ])


def check_case(cli, path, weights, k, tolerance, space, report, tag, expected_report,
               *, steps=None, report_capacity=None, gate_need=None):
    n = len(weights)
    count = min(k, n // 2)
    capacity = len(report) if report_capacity is None else report_capacity
    occupied = n + 2 + capacity
    headers = min(2, space) if count else 0
    selected = count * sum(space >= 2 + rank * count for rank in (1, 2))
    peak = occupied + headers + selected
    # Only k = 0 excludes the deep branch at dispatch. In that case the
    # seed calls set the two-frame peak before auditWeights runs.
    peak_frames = 5 if k else 2
    steps = steps if steps is not None else 2 * (77*n*n + 113*n + 7) + 128 * (n + 1)
    args = (weights, report, capacity, k, tolerance, tag)
    path.write_text(program(*args, cells=occupied + space, steps=steps, frames=5))
    checked = check_summary(cli, path, cells=peak, frames=peak_frames)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'unpack', need=3, spent=3, returned=0, cells=occupied)
    check_array(lines, 'drop weights ', weights, n)
    check_array(lines, 'drop report ', expected_report, capacity)

    event, ledger = trace_event(lines, 'call auditWeights(')
    charge = fields(event)
    state = fields(ledger)
    require(charge['spent'] + charge['returned'] == charge['need'], event)
    if headers < 2:
        require(charge['need'] == charge['spent'], event)
    require(state['work'] == charge['spent'] and state['held'] == 0, ledger)
    require(state['cells'] == occupied and state.get('during', occupied) == peak, ledger)
    work = sum(fields(line.split(' | ')[1])['work'] for line in lines[:-1])
    total(lines, free=steps-work, work=work)

    if gate_need is not None:
        require(charge['need'] == gate_need, event)
        call = lines.index(f'{event} | {ledger}')
        setup = sum(fields(line.split(' | ')[1])['work'] for line in lines[:call])
        admitted = setup + gate_need
        # Withhold the unpack and drop budget until after the call so it
        # cannot cover a missing step at the audit's entry gate.
        deferred = 5
        path.write_text(program(*args, cells=occupied + space, steps=admitted + deferred,
                                frames=5, deferred=deferred))
        check_summary(cli, path, cells=peak, frames=peak_frames)
        gated = invoke(cli, 'trace', path).splitlines()
        require(trace_event(gated, 'call auditWeights(')[0] == event, gated)
        total(gated, free=admitted + deferred - work, work=work)

        path.write_text(program(*args, cells=occupied + space, steps=admitted + deferred - 1,
                                frames=5, deferred=deferred))
        reject(cli, path, f'need {gate_need} free steps, only {gate_need - 1} guaranteed')

        if peak_frames == 5:
            path.write_text(program(*args, cells=occupied + space, steps=steps, frames=4))
            reject(cli, path, 'dispatch needs 5 frames, capacity 4')

    return (charge['need'], *(line for line in checked.splitlines()
                              if line.startswith(('own ', '  ', 'pool '))))


def development_cases():
    for name, inputs, expected, budget in cases():
        weights = inputs['weights']
        k = inputs['k']
        # The original fixtures measure free cells after both shortlist headers.
        space = 2 + inputs['free_cells']
        if expected['status'] == 'ok':
            tag = 'Ready'
        else:
            tag = 'LowFull' if inputs['free_cells'] < min(k, len(weights) // 2) else 'HighFull'
        yield name, (weights, k, inputs['tolerance'], space, inputs['initial_report'],
                     tag, expected['report']), dict(steps=budget,
                                                   gate_need=9465 if name == 'visible-1' else None)


def allocation_cases():
    for name, space, report, tag, output, gate_need in (
        ('first_header_refusal', 0, REPORT, 'LowFull', REPORT, 10),
        ('second_header_refusal', 1, REPORT, 'HighFull', REPORT, 13),
        ('smallest_refusal', 2, REPORT, 'LowFull', REPORT, 4586),
        ('largest_refusal', 5, REPORT, 'HighFull', REPORT, 9162),
        ('short_report', 8, [91], 'Short', [91], 9180),
        ('empty_report', 8, [], 'Short', [], None),
        ('preserve_report_suffix', 8, [91, 42, 202], 'Ready', [2, 23, 202], None),
    ):
        yield name, (WEIGHTS, 3, 10, space, report, tag, output), dict(
            report_capacity=4 if len(report) > 2 else 2, gate_need=gate_need)

    for name, weights, k, report, tag, output in (
        ('empty_no_spare', [], WORD_MAX, REPORT, 'Ready', [0, 0]),
        ('singleton_no_spare', [WORD_MAX], WORD_MAX, REPORT, 'Ready', [0, 0]),
        ('disabled_large_no_spare', list(range(40, -1, -1)), 0, REPORT, 'Ready', [0, 0]),
        ('disabled_short_no_spare', WEIGHTS, 0, [91], 'Short', [91]),
        ('disabled_suffix_no_spare', WEIGHTS, 0, [91, 42, 202], 'Ready', [0, 0, 202]),
    ):
        yield name, (weights, k, 10, 0, report, tag, output), dict(
            report_capacity=4 if len(report) > 2 else 2,
            gate_need=17 if name == 'disabled_large_no_spare' else None)


def check_followup(cli, path):
    """Measure how a retained growth estimate affects a second call."""
    declarations = """
      use "parcel-audit.vlib";
      own fn inspectOnly(array, array, word k, word tolerance) returns (array, array)
      prove { grant <= 385*capacity*capacity + 2059*capacity + 2651; } {
        call auditWeights(k, tolerance);
        match { Ready { first {} } Short {} LowFull {} HighFull {} }
      }
      own fn inspectAndLimit(array, array, word k, word tolerance) returns (array, array)
      prove { grant <= 385*capacity*capacity + 2067*capacity + 2654; } {
        call auditWeights(k, tolerance);
        match { Ready { first { borrow clamp(tolerance); } } Short {} LowFull {} HighFull {} }
      }
      fn clamp(mut array weights, word ceiling) steps infer {
        for w in weights { set w = select(w > ceiling, ceiling, w); }
      }
    """
    costs = []
    for name, output, grant in (
        ('inspectOnly', WEIGHTS, 9468),
        ('inspectAndLimit', [min(10, w) for w in WEIGHTS], 9527),
    ):
        body = '\n'.join([
            'array weights;',
            *(f'push weights {w};' for w in WEIGHTS),
            'array report; push report 91; push report 42;',
            f'let (weights, report) = call {name}(weights, report, 3, 10);',
            'drop weights; drop report;',
        ])
        fixture(path, declarations, body, steps=grant + 27, cells=20, frames=6)
        checked = check_summary(cli, path, cells=20, frames=6)
        exits = [row for row in checked.splitlines() if row.startswith('  on ParcelAudit.')]
        require(len(exits) == 4 and all(row.endswith('growth at_most 0') for row in exits), exits)
        lines = invoke(cli, 'trace', path).splitlines()
        event, ledger = trace_event(lines, f'call {name}(')
        require(fields(event)['need'] == grant, event)
        require(fields(ledger)['cells'] == 12 and fields(ledger)['during'] == 20, ledger)
        check_array(lines, 'drop report ', [2, 23], 2)
        check_array(lines, 'drop weights ', output, 8)
        costs.append(fields(event)['spent'])
    # The loop runs on the original seven words, after scratch was released.
    require(costs[1] - costs[0] == 8 * len(WEIGHTS) + 3, costs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    contract = (LIBRARY / 'shortlist.vlib').read_text()
    summaries = {}
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        path = folder / 'parcel-audit.v'
        for name in (*PROVIDERS, 'descent.vlib', 'parcel-report.vlib', 'audit.vlib',
                     'parcel-audit.vlib', 'tickets.vlib'):
            shutil.copyfile(LIBRARY / name, folder / name)
        for provider in PROVIDERS:
            (folder / 'shortlist.vlib').write_text(contract.replace('heap.vlib', provider))
            check_followup(cli, path)
            for name, args, kwargs in (*development_cases(), *allocation_cases()):
                try:
                    summary = check_case(cli, path, *args, **kwargs)
                    require(summaries.setdefault(name, summary) == summary,
                            'public preflight changed after switching providers')
                except (KeyError, ValueError) as error:
                    raise ValueError(f'{name} ({provider}): {error}') from error
    print(f'Owned parcel audit passed {len(summaries)} cases per provider.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
