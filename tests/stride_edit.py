#!/usr/bin/env -S python3 -B
"""Check the meter example before and after extracting a writing helper."""

from bounded import trace
from checked_index import scalar_call
from explore import rejected
from library_cases import cli_path, client_path
from selection_baseline import fields
from shortlist import LIBRARY, MODES, invoke, require


EXAMPLE = LIBRARY / 'stride-edit.v'
SOURCE = EXAMPLE.read_text()
COLLECT = 'collectCounts(meters, 0)'
ACCESSES = ['load 1', 'store 1', 'load 3', 'store 3']
CLEARED = [11, 0, 25, 0, 38]


def funded(source, opening):
    return source.replace('pool steps 120', f'pool steps {opening}').replace(
        'draw 120;', f'draw {opening};')


def compare(cli, path):
    # In the original, the caller can read and clear the checked slot directly.
    start = SOURCE.index('  fn clearAt(')
    end = SOURCE.index('  fn collectCounts(')
    original = (SOURCE[:start] + SOURCE[end:]).replace(
        'call clearAt(meters, pos + 1) into count;',
        'load meters[slot] into count;\n        store meters[slot] 0;')
    ordinary = SOURCE.replace(' prove { amortize pos by 2; }', '')

    # Two full visits cost 22 each before extraction and 33 each afterwards.
    # Add 8 for locals, setup and return, plus 9 for the trailing ID.
    for source, bound, grant, spent, frames, opening in [
        (original.replace('frames 2', 'frames 1'), '11*n + 17', 72, 61, 1, 90),
        (SOURCE, '17*n + 17', 102, 83, 2, 120),
        (ordinary, '33*n + 8', 173, 83, 2, 191),
    ]:
        path.write_text(funded(source, opening))
        summary = invoke(cli, 'check', path)
        require(f'steps at_most {bound} frames {frames}' in summary, summary)
        require(f'peak cells=13 slots=0 frames={frames}' in summary, summary)
        funding = invoke(cli, 'funding', path)
        require(f'work<={spent + 19} minimum-initial={opening} limiting-transfer=8 gate={grant + 1}'
                in funding, funding)
        scalar_call(trace(cli, path, ACCESSES), COLLECT, result=13, reserved=grant,
                    spent=spent, words=CLEARED, capacity=8)


def prices(cli):
    # Dropping dispatch reduces the peak visit from 33 to 32. Dividing by
    # the stride and rounding up gives a rate of 17 or 16 per input word.
    for mode in MODES:
        rate, frames = (16, 1) if mode.startswith('inline') else (17, 2)
        bound = f'{rate}*n + 17'
        price = invoke(cli, 'price', EXAMPLE, 'collectCounts', mode, bound, str(frames))
        require(f'target steps at_most {bound} frames {frames}' in price, price)
        quote = invoke(cli, 'quote', EXAMPLE, 'collectCounts', mode, '5', '8', '--words', '0')
        grant = 5 * rate + 17
        require(fields(quote) == dict(reserved=grant, frames=frames, ceiling=grant), quote)
    rejected(cli, 'check', EXAMPLE, '--draw', '119',
             contains='need 103 free steps, only 102 guaranteed')
    rejected(cli, 'check', EXAMPLE, '--frames', '1',
             contains='dispatch needs 2 frames, capacity 1')


def collect_twice(cli, path):
    # The first call spends 84 including dispatch. The second still needs
    # 103 at entry. Writing the old count costs as much as writing zero.
    call = f'call {COLLECT};'
    twice = funded(SOURCE.replace(call, f'{call}\n  {call}'), 120 + 84)
    broken = twice.replace('store meters[i] 0;', 'store meters[i] count;')
    for source, words, second in [(twice, CLEARED, 0), (broken, [11, 9, 25, 4, 38], 13)]:
        path.write_text(source)
        lines = trace(cli, path, ACCESSES * 2)
        calls = [line for line in lines if line.startswith(f'call {COLLECT} ')]
        require(len(calls) == 2, calls)
        for line, result in zip(calls, [13, second]):
            scalar_call([line], COLLECT, result=result, reserved=102, spent=83,
                        words=words, capacity=8)
        require('total host=0 free=18 work=186 burned=0' in lines, lines)


if __name__ == '__main__':
    checker = cli_path(__doc__)
    with client_path() as client:
        compare(checker, client)
        prices(checker)
        collect_twice(checker, client)
    print('Meter edits matched their prices. A faulty store collected the same counts twice.')
