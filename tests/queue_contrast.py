#!/usr/bin/env -S python3 -B
"""Development controls on an exposed task. Never modify the archived score."""

from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from selection_baseline import fields, array_words
from shortlist import ROOT, invoke, require


TRIAL = ROOT / 'trials/15-queue-service'
ORIGINAL = TRIAL / 'attempt-1.vlib'


def cases():
    for size in range(4):
        for pending in product(range(3), repeat=size):
            for budget, limit in product(range(4), repeat=2):
                yield pending, budget, limit


def oracle(pending, budget, limit):
    # Priority implies that the service received by an entire prefix is
    # its clipped demand capped at the original budget. Difference adjacent
    # prefixes, without maintaining a mutable budget or visiting in V.
    prefixes = [min(budget, sum(min(x, limit) for x in pending[:i]))
                for i in range(len(pending) + 1)]
    result = [x - (after - before) for x, before, after
              in zip(pending, prefixes, prefixes[1:])]
    return result, budget - prefixes[-1]


def body_price(n):
    bind, enter, leave = 1 + 1, 1, 1 + 1
    select = 3 + 2 + 1  # reads, minima and assignment
    subtract = 2 + 1 + 1
    return bind + enter + n * (1 + select + 2 * subtract) + leave


def controls():
    source = ORIGINAL.read_text()
    yield 'ignore-limit', (TRIAL / 'ignore-limit.vlib').read_text()
    for name, before, after in [
            ('reverse-priority', 'in pending', 'in reverse pending'),
            ('stale-budget', 'budget - served', 'budget - 0'),
            ('excess-service', 'min(waiting,', 'min(limit,'),
            ('no-write', 'waiting - served', 'waiting - 0'),
            ('wrong-return', 'return budget', 'return served')]:
        require(source.count(before) == 1, f'{name} control no longer applies')
        yield name, source.replace(before, after)


def client(path, provider, rows):
    # Every call starts with a fresh allocation. Never let one bad answer
    # contaminate the input or admission of another case.
    lines = []
    for pending, budget, limit in rows:
        lines.append('array pending;')
        lines.extend(f'push pending {w};' for w in pending)
        lines.extend([f'call serve(pending, {budget}, {limit});', 'drop pending;'])
    path.write_text(f'pool steps 4096 cells 7 slots 0 frames 1 {{\n'
                    f'use "{provider}";\ndraw 4096;\n' + '\n'.join(lines) + '\n}\n')


def observe(cli, path, rows):
    lines = invoke(cli, 'trace', path).splitlines()
    events = [line.split(' | ', 1) for line in lines if line.startswith('call serve(')]
    observed = []
    for (pending, _, _), (event, ledger) in zip(rows, events, strict=True):
        cost = body_price(len(pending))
        row = fields(event)
        require(row['reserved'] == row['spent'] == cost and row['returned'] == 0, event)
        require(fields(ledger)['work'] == cost + 1, ledger)
        observed.append((array_words(event), row['result']))
    return observed


def run(cli, tmp):
    source = tmp / 'reference.vlib'
    source.write_bytes(ORIGINAL.read_bytes())
    left, right = tmp / 'original.v', tmp / 'changed.v'
    rows = list(cases())
    providers = {}
    for name, code in controls():
        path = tmp / f'{name}.vlib'
        path.write_text(code)
        invoke(cli, 'check', path, '--against', source, 'serve')
        providers[name] = path

    mismatches = {name: [0, 0, 0] for name in providers}
    for start in range(0, len(rows), 32):
        batch = rows[start:start+32]
        client(left, source.name, batch)
        answers = [oracle(*row) for row in batch]
        require(observe(cli, left, batch) == answers, batch)
        for name, provider in providers.items():
            client(right, provider.name, batch)
            actual = observe(cli, right, batch)
            first, position = None, 1  # the draw
            for (pending, _, _), expected, answer in zip(batch, answers, actual, strict=True):
                position += len(pending) + 2  # array, pushes, call
                if answer != expected:
                    mismatches[name][0] += 1
                    mismatches[name][1] += answer[0] != expected[0]
                    mismatches[name][2] += answer[1] != expected[1]
                    if first is None:
                        first = position
                position += 1  # drop
            report = invoke(cli, 'compare', left, right, accept=first is None)
            if first is not None:
                require(f'event {first} (call serve)' in report, report)
    for name, (wrong, arrays, returns) in mismatches.items():
        require(wrong > 0, f'undetected control: {name}')
        print(f'{name}: {wrong}/{len(rows)} wrong, {arrays} arrays, {returns} return values')


if __name__ == '__main__':
    with TemporaryDirectory() as folder:
        run(sys.argv[1], Path(folder))
