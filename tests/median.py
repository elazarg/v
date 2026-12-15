#!/usr/bin/env -S python3 -B
"""Compare online two-heap medians with sorting the accepted prefix."""

from random import Random

from library_cases import cli_path, client_path, push_capacity
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, invoke, require


MAX = 4294967295
EXAMPLE = LIBRARY / 'median.v'
HEADER = EXAMPLE.read_text().split('  draw 3000;')[0]


def dropped(lines, name):
    return array_words(trace_event(lines, f'drop {name} ')[0])


def accepted(words, available):
    # The next heap to grow depends only on the number of accepted samples.
    # The replacement block has to fit before the old block is freed.
    sizes, capacities, result = [0, 0], [0, 0], []
    for word in words:
        side = len(result) % 2
        if sizes[side] == capacities[side]:
            block = max(1, 2 * capacities[side])
            if sum(capacities) + block > available:
                continue
            capacities[side] = block
        result.append(word)
        sizes[side] += 1
    return sorted(result)


def run(cli, path, words, *, cells=256, report=(21, 22, 23), occupied=None):
    source = [HEADER.replace('steps 3000 cells 15', f'steps 500000 cells {cells}'),
              'draw 500000;', 'array low;', 'array high;', 'array report;',
              *(f'push report {x};' for x in report)]
    if occupied:
        source.append(f'push {occupied} 99;')
    source.extend(['let feed = call openMedian(low, high);',
                   *(f'let feed = call sample(feed, {x});' for x in words),
                   'let ((low, high), report) = call summarize(feed, report);',
                   'drop report;', 'drop low;', 'drop high;', '}'])
    path.write_text('\n'.join(source) + '\n')
    lines = invoke(cli, 'trace', path).splitlines()
    low, high, actual = (dropped(lines, name) for name in ('low', 'high', 'report'))
    if occupied:
        require(low == ([99] if occupied == 'low' else []) and
                high == ([99] if occupied == 'high' else []) and actual == list(report), lines)
        return
    report_cap = push_capacity(len(report))
    ordered = accepted(words, cells - 3 - report_cap)
    mid = (len(ordered) + 1) // 2
    require(sorted(low) == ordered[:mid] and sorted(high) == ordered[mid:], lines)
    require(all(low[(i-1)//2] >= low[i] for i in range(1, len(low))), low)
    require(all(high[(i-1)//2] <= high[i] for i in range(1, len(high))), high)
    expected = list(report)
    if ordered and len(report) >= 2:
        expected[:2] = [ordered[mid-1], ordered[len(ordered)//2]]
    require(actual == expected, (words, cells, actual, expected))
    for line in lines:
        if line.startswith('call '):
            call, ledger = map(fields, line.split(' | '))
            require(call['spent'] + call['returned'] == call['need'] and
                    ledger['work'] == call['spent'] and ledger['held'] == 0, line)
    return low, high


def check_retry(cli):
    for cells, middle, offer, retry in ((14, [7, 7], 26, 67),
                                        (15, [7, 8], 29, 124),
                                        (17, [7, 8], 124, 3)):
        trace = invoke(cli, 'trace', EXAMPLE, '--cells', str(cells))
        if cells == 15:
            require(trace == EXAMPLE.with_suffix('.out').read_text(), trace)
        lines = trace.splitlines()
        require(dropped(lines, 'report') == middle, trace)
        for fn, spent in [('sample', offer), ('retryMedian', retry)]:
            event, ledger = trace_event(lines, f'call {fn}(feed, 7) ')
            require(fields(event)['spent'] == fields(ledger)['work'] == spent, event)
    error = invoke(cli, 'trace', EXAMPLE, '--frames', '3', accept=False)
    require('dispatch needs 4 frames' in error, error)


def main():
    cli = cli_path(__doc__)
    check_retry(cli)
    with client_path('median', 'heap', 'descent') as path:
        rng = Random(91)
        stream = [MAX, MAX, 0, 0] + [rng.randrange(2**32) for _ in range(28)]
        for i in range(len(stream) + 1):
            run(cli, path, stream[:i])
        for words in (range(40), reversed(range(40)), [42]*30, [0, MAX]*20):
            run(cli, path, list(words))
        for cells in range(6, 32):
            run(cli, path, stream, cells=cells, report=(0, 0))
        for report in ((), (91,)):
            run(cli, path, stream, report=report)
        for name in ('low', 'high'):
            run(cli, path, [1], occupied=name)
        # Both crossing directions must leave even the heap layout intact on refusal.
        for prefix, x, cells in (([2, 9], 18, 8), ([2, 9, 6], 0, 9)):
            before = run(cli, path, prefix, cells=cells, report=(0, 0))
            after = run(cli, path, prefix + [x], cells=cells, report=(0, 0))
            require(before == after, (before, after))
    print('Online median checks passed.')


if __name__ == '__main__':
    main()
