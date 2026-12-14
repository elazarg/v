#!/usr/bin/env -S python3 -B
"""Check bounded visits, checked addresses, and entry prices through the CLI."""

import argparse
from pathlib import Path
import shutil
import tempfile

from checked_index import scalar_call
from duplex import array_drop, receipt, reject
from explore import indexed
from selection_baseline import fields
from shortlist import LIBRARY, ROOT, invoke, require


WORD_MAX = (1 << 32) - 1
PEAK = (LIBRARY / 'peak.vlib').read_text()
SWAP = """
  fn swapAtLinks(mut array data, word offset, word peer) returns word steps infer {
    let saved = 0;
    repeat bits(len(data)) {
      if index old = offset + 1 in data {
        if index target = peer in data {
          set offset = 4294967295;
          load data[old] into saved;
          swap data[old] data[target];
          set peer = saved;
          next;
        } else { break; }
      } else { break; }
    }
    return saved;
  }
"""


def fixture(path, declarations, words, command, *, spare=0, frames=1,
            steps=10000, draw=None):
    initialized = len(words) + spare
    capacity = 1 << (initialized - 1).bit_length() if initialized else 0
    first_draw = steps if draw is None else draw
    lines = [
        f'pool steps {steps} cells {2 * capacity + 1} slots 0 frames {frames} {{',
        declarations,
        f'  draw {first_draw};',
        '  array data;',
        *(f'  push data {word};' for word in words),
        *('  push data 0;' for _ in range(spare)),
        *('  pop data;' for _ in range(spare)),
        f'  {command}',
    ]
    if first_draw < steps:
        lines.append(f'  draw {steps - first_draw};')
    lines.extend(['  drop data;', '}', ''])
    path.write_text('\n'.join(lines))
    return capacity


def trace(cli, path, accesses):
    stdout, stderr = (stream.decode() for stream in indexed(cli, path))
    require(stdout == invoke(cli, 'trace', path), stdout)
    require(stderr.splitlines() == accesses, f'{path}\n{stderr}\nexpected {accesses}')
    return stdout.splitlines()


def compress_reference(words, start):
    """Determine which links have a self-root, then price the two visits."""
    path = []
    visited = set()
    node = start
    while node < len(words) and node not in visited:
        path.append(node)
        visited.add(node)
        node = words[node]

    result = list(words)
    if path and node == path[-1]:
        for child in path[:-1]:
            result[child] = node
        writes = path[:-2]
        direct = path[max(len(path) - 2, 0)]
        accesses = [f'load {child}' for child in path]
        for child in writes:
            accesses.extend([f'load {child}', f'store {child}'])
        accesses.append(f'load {direct}')
        return result, accesses, 20 + 11 * len(path) + 14 * len(writes) + 9

    node = start
    accesses = []
    for _ in words:
        if node >= len(words):
            return result, accesses, 15 + 11 * len(accesses) + 3
        accesses.append(f'load {node}')
        node = words[node]
    return result, accesses, 15 + 11 * len(accesses)


def check_links(cli, path):
    library = LIBRARY / 'links.vlib'
    example = LIBRARY / 'links.v'
    invoke(cli, 'check', library)
    actual = invoke(cli, 'trace', example)
    require(actual == example.with_suffix('.out').read_text(), actual)
    short = invoke(cli, 'check', example, '--draw', '237', accept=False)
    require('need 145 free steps, only 144 guaranteed' in short, short)
    shutil.copyfile(library, path.with_name(library.name))
    for words, start, spare in (
        ([], 0, 0),
        ([], WORD_MAX, 1),
        ([0], 0, 0),
        ([WORD_MAX], 0, 0),
        ([2, 1, 2], 0, 0),
        ([3, 2, 1, 4, 4], 0, 0),
        ([3, 2, 1, 4, 4], 1, 0),
        ([2, 3, 1, 3], 0, 1),  # The last permitted visit reaches the root.
        ([1, 2, 3, WORD_MAX], 0, 0),  # All visits used before an invalid index.
        ([1, WORD_MAX, 0, 0], 0, 0),
        ([1, 2, 1, 3], 0, 0),  # A tail feeding into a cycle.
        ([0, 1, 2], 3, 1),  # The uninitialized slot is inside capacity.
    ):
        capacity = fixture(path, '  use "links.vlib";', words,
                           f'let data = call compressPath(data, {start});',
                           spare=spare, frames=2)
        result, accesses, spent = compress_reference(words, start)
        lines = trace(cli, path, ['call compressPath', *accesses])
        array_drop(lines, 'data', result, capacity)
        grant = 25 * len(words) + 20
        receipt(lines, f'call compressPath(data, {start})', need=grant,
                spent=spent, returned=grant - spent, held=0,
                cells=capacity + 1, peak=capacity + 1)


def peak_reference(words, last):
    if last >= len(words):
        return WORD_MAX, [], 15
    prefix = words[:last + 1]
    peak = prefix.index(max(prefix))
    lower, upper = 0, last
    accesses = []
    work = 19
    while lower < upper:
        mid = (lower + upper) // 2
        accesses.extend([f'load {mid}', f'load {mid + 1}'])
        if mid < peak:
            lower = mid + 1
            work += 31
        else:
            upper = mid
            work += 29
    return peak, accesses, work + 5


def check_fixed(cli, path):
    grant = 32 * 31 + 19
    for words, last in (
        ([], 0),
        ([5], WORD_MAX),
        ([5], 0),
        ([1, 5, WORD_MAX, 9, 4, 3, 2], 6),
        ([1, 5, WORD_MAX, 9, 4, 3, 2], 1),
        (list(range(65)), 64),
        (list(range(64, -1, -1)), 64),
    ):
        command = f'findPeak(data, {last})'
        capacity = fixture(path, PEAK, words, f'call {command};')
        result, accesses, spent = peak_reference(words, last)
        lines = trace(cli, path, accesses)
        scalar_call(lines, command, result=result, reserved=grant, spent=spent,
                    words=words, capacity=capacity)
    price = invoke(cli, 'price', path, 'findPeak', 'direct', str(grant), '1')
    require(f'target steps at_most {grant} frames 1' in price, price)

    # A zero count skips a body even when both checked positions would hit.
    zero = SWAP.replace('repeat bits(len(data))', 'repeat 0')
    command = f'swapAtLinks(data, {WORD_MAX}, 0)'
    capacity = fixture(path, zero, [1], f'call {command};')
    lines = trace(cli, path, [])
    scalar_call(lines, command, result=0, reserved=6, spent=6, words=[1], capacity=capacity)


def swap_reference(words, offset, peer):
    result = list(words)
    accesses = []
    spent, saved = 6, 0
    for _ in range(max(1, len(words).bit_length())):
        old = (offset + 1) & WORD_MAX
        if old >= len(words):
            return result, saved, accesses, spent + 5
        if peer >= len(words):
            return result, saved, accesses, spent + 7
        saved = result[old]
        result[old], result[peer] = result[peer], result[old]
        accesses.extend([f'load {old}', f'swap-left {old}', f'swap-right {peer}'])
        offset, peer = WORD_MAX, saved
        spent += 19
    return result, saved, accesses, spent


def check_bits(cli, path):
    formula = '19*bits(n) + 6'
    for words, offset, peer, spare in (
        ([], WORD_MAX, 0, 0),
        ([0], WORD_MAX, 0, 0),
        ([0], WORD_MAX, 1, 1),
        ([1, 2, 0], WORD_MAX, 0, 0),
        ([0, 0, 3, 0], 1, 1, 0),
        ([0, 0, WORD_MAX, 0], 1, 1, 0),
        ([0, 0, 0], 2, 0, 1),
        ([0] * 16, WORD_MAX, 0, 1),
    ):
        command = f'swapAtLinks(data, {offset}, {peer})'
        capacity = fixture(path, SWAP, words, f'call {command};', spare=spare)
        result, saved, accesses, spent = swap_reference(words, offset, peer)
        grant = 19 * max(1, len(words).bit_length()) + 6
        lines = trace(cli, path, accesses)
        scalar_call(lines, command, result=saved, reserved=grant, spent=spent,
                    words=result, capacity=capacity)
        for mode in ('direct', 'inline'):
            price = invoke(cli, 'price', path, 'swapAtLinks', mode, formula, '1')
            require(f'target steps at_most {formula} frames 1' in price, price)
            quote = invoke(cli, 'quote', path, 'swapAtLinks', mode,
                           str(len(words)), str(capacity), '--words', str(offset), str(peer))
            require(fields(quote) == {'reserved': grant, 'frames': 1, 'ceiling': grant}, quote)

    # Keep the cleanup tick with the host until the call settles.
    command = f'call swapAtLinks(data, {WORD_MAX}, 0);'
    fixture(path, SWAP, [0], command, steps=30, draw=29)
    lines = trace(cli, path, ['load 0', 'swap-left 0', 'swap-right 0'])
    require(lines[-1] == 'total host=0 free=0 work=30 burned=0', lines[-1])
    fixture(path, SWAP, [0], command, steps=30, draw=28)
    reject(cli, path, 'need 26 free steps, only 25 guaranteed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'bounded.v'
        check_links(cli, path)
        check_fixed(cli, path)
        check_bits(cli, path)
    print('Bounded traversal checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
