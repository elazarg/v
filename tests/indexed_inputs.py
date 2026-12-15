#!/usr/bin/env -S python3 -B
"""Check bounded, fixed-length edits with two shared input buffers."""

import argparse
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from bounded import WORD_MAX, trace
from checked_index import fixture
from duplex import array_drop, reject
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


ADD_AT = '''
fn addAt(mut array dst, array left, array right, word out, word a, word b)
    returns word steps infer {
  let result = 0;
  let other = 0;
  if index target = out in dst {
    if index x = a in left {
      if index y = b in right {
        load left[x] into result;
        load right[y] into other;
        set result = result + other;
        store dst[target] result;
      }
    }
  }
  return result;
}
'''


def capacity(words):
    return 1 << (len(words) - 1).bit_length() if words else 0


def source(arrays, signature, after_call=''):
    lines = []
    for name, words in arrays.items():
        lines.append(f'array {name};')
        lines.extend(f'push {name} {word};' for word in words)
    lines.extend((f'call {signature};', after_call))
    lines.extend(f'drop {name};' for name in arrays)
    return '\n'.join(lines)


def check_call(cli, path, arrays, signature, expected, result=None, charge=None):
    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, f'call {signature} -> ok ')
    detail = fields(event)
    occupied = sum(capacity(words) + 1 for words in arrays.values())
    account = fields(ledger)
    require(array_words(event) == expected and detail.get('result') == result, event)
    require(detail['length'] == len(expected) and detail['capacity'] == capacity(arrays['dst']), event)
    require(detail['reserved'] == detail['spent'] + detail['returned'], event)
    if charge is not None:
        require((detail['reserved'], detail['spent']) == charge, event)
    require(account['cells'] == occupied and account.get('during', occupied) == occupied, ledger)
    require(account['work'] == detail['spent'] + 1 and account['held'] == 0, ledger)
    for name, words in arrays.items():
        array_drop(lines, name, expected if name == 'dst' else words, capacity(words))
    return detail


def matrix_reference(dst, left, right, width):
    product = list(dst)
    if not 0 < width <= 65536:
        return product
    for row, start in enumerate(range(0, min(len(dst), width ** 2), width)):
        left_row = left[start:start + width]
        for col in range(min(width, len(dst) - start)):
            right_col = right[col:width ** 2:width]
            if len(left_row) == len(right_col) == width:
                product[row * width + col] = sum(x * y for x, y in zip(left_row, right_col)) & WORD_MAX
    return product


def check_matrix(cli, path):
    dense_left = [1, 2, 3, 4]
    dense_right = [5, 6, 7, 8]
    for dst, left, right, width in (
        ([0] * 4, dense_left, dense_right, 2),
        ([9], dense_left, dense_right, 2),
        ([9] * 6, dense_left, dense_right, 2),
        ([9] * 4, dense_left[:3], dense_right, 2),
        ([9] * 4, dense_left, dense_right[:3], 2),
        ([], dense_left, dense_right, 2),
        ([9] * 4, [], dense_right, 2),
        ([9] * 4, dense_left, [], 2),
        ([], [], [], 2),
        ([9] * 4, dense_left, dense_right, 0),
        ([9] * 4, dense_left, dense_right, 65537),
        ([9] * 4, [WORD_MAX, 2, 3, WORD_MAX], [2, WORD_MAX, WORD_MAX, 2], 2),
        ([0] * 9, list(range(1, 10)), list(range(9, 0, -1)), 3),
        ([9] * 4, dense_left, None, 2),
    ):
        arrays = {'dst': dst, 'left': left}
        if right is not None:
            arrays['right'] = right
        reader = 'left' if right is None else 'right'
        signature = f'multiplySquare(dst, left, {reader}, {width})'
        fixture(path, 'use "matrix.vlib";', source(arrays, signature),
                cells=64, steps=100000, frames=1)
        expected = matrix_reference(dst, left, left if right is None else right, width)
        check_call(cli, path, arrays, signature, expected)


def gather_reference(dst, offsets, table):
    written = {i: table[offset] for i, offset in enumerate(offsets[:len(dst)]) if offset < len(table)}
    return [written.get(i, word) for i, word in enumerate(dst)], len(written)


def check_gather(cli, path):
    reference = LIBRARY / 'gather.vlib'
    alternate = reference.read_text().replace('repeat len(offsets)', 'repeat len(dst)')
    candidate = path.with_name(reference.name)
    candidate.write_text(alternate)
    invoke(cli, 'check', candidate, '--against', reference, 'gather')
    for dst, offsets, table in (
        ([9] * 5, [2, 0, 3, 1, WORD_MAX], [31, 47, 83]),
        ([99], [1, 0], [3, 8]),
        ([99, 88], [0], [7]),
        ([], [0], [7]),
        ([99], [], [7]),
        ([99], [0], []),
        ([], [], []),
        ([9] * 3, [2, 0, 1], None),
    ):
        arrays = {'dst': dst, 'offsets': offsets}
        if table is not None:
            arrays['table'] = table
        reader = 'offsets' if table is None else 'table'
        signature = f'gather(dst, offsets, {reader})'
        fixture(path, 'use "gather.vlib";', source(arrays, signature),
                cells=40, steps=1000, frames=1)
        expected, written = gather_reference(dst, offsets, offsets if table is None else table)
        # Both providers cover the common prefix. The longer driver
        # pays to discover a missing position after the last shared word.
        candidate.write_text(reference.read_text())
        first = check_call(cli, path, arrays, signature, expected, written)
        candidate.write_text(alternate)
        second = check_call(cli, path, arrays, signature, expected, written)
        difference = 3 if len(offsets) > len(dst) else -5 if len(dst) > len(offsets) else 0
        require(first['reserved'] == second['reserved'], (first, second))
        require(first['spent'] - second['spent'] == difference, (first, second))


def check_positions(cli, path):
    # Offset 3 fits the capacity of every buffer but is outside its initialized words.
    arrays = {'dst': [80, 81, 82], 'left': [2, 3, 5], 'right': [7, 11, 13]}
    for positions, expected, result, spent in (
        ((1, 2, 0), [80, 12, 82], 12, 23),
        ((3, 2, 0), arrays['dst'], 0, 8),
        ((1, 3, 0), arrays['dst'], 0, 10),
        ((1, 2, 3), arrays['dst'], 0, 12),
    ):
        args = ', '.join(map(str, positions))
        signature = f'addAt(dst, left, right, {args})'
        fixture(path, ADD_AT, source(arrays, signature), cells=18, steps=57)
        check_call(cli, path, arrays, signature, expected, result, (23, spent))

    signature = 'addAt(dst, left, right, 1, 2, 0)'
    fixture(path, ADD_AT, source(arrays, signature, 'draw 3;'), cells=18, steps=57, draw=54)
    check_call(cli, path, arrays, signature, [80, 12, 82], 12, (23, 23))
    fixture(path, ADD_AT, source(arrays, signature, 'draw 4;'), cells=18, steps=57, draw=53)
    reject(cli, path, 'need 24 free steps, only 23 guaranteed')


def check_control(cli, path):
    # A frozen address belongs to its reader, even after its source word
    # changes. Only the chosen arm and the common continuation can read it.
    fn = """
      fn pick(mut array dst, array input, word mode) returns word steps infer {
        let i = 0;
        let x = 0;
        if mode == 0 { return 7; }
        if mode > 1 { set i = 1; }
        if index src = i in input {
          set i = 0;
          load input[src] into x;
          if index out = i in dst { store dst[out] x; }
        }
        if x { return x; } else { return 8; }
      }
    """
    arrays = {'dst': [42], 'src': [0, 13]}
    for mode, value, result, events in (
        (0, 42, 7, []),
        (1, 0, 8, ['load input 0', 'store 0']),
        (2, 13, 13, ['load input 1', 'store 0']),
    ):
        signature = f'pick(dst, src, {mode})'
        fixture(path, fn, source(arrays, signature))
        check_call(cli, path, arrays, signature, [value], result)
        trace(cli, path, events)

    # An unused reader is still an input to the effect, even on a path
    # that only returns a constant. The replacement contract must see it.
    stub = fn[:fn.index('let i')] + 'return 7; }'
    fixture(path, stub, source(arrays, 'pick(dst, src, 0)'))
    check_call(cli, path, arrays, 'pick(dst, src, 0)', [42], 7, (2, 2))
    fixture(path, fn.replace('else { return 8; }', ''))
    reject(cli, path, 'requires a result on success')


def check_two_writes(cli, path):
    # The second pass sees the first pass's writes in the same loan.
    fn = """
      fn twice(mut array dst, array input) steps infer {
        let i = 0;
        let x = 0;
        repeat len(input) {
          if index src = i in input {
            if index out = i in dst {
              load input[src] into x;
              store dst[out] x;
            }
          }
          set i = i + 1;
          next;
        }
        set i = 0;
        repeat len(dst) {
          if index out = i in dst {
            load dst[out] into x;
            set x = x + x;
            store dst[out] x;
          }
          set i = i + 1;
          next;
        }
      }
    """
    arrays = {'dst': [7, 11], 'src': [9]}
    call = 'twice(dst, src)'
    fixture(path, fn, source(arrays, call), steps=300, cells=5)
    check_call(cli, path, arrays, call, [18, 22])
    trace(cli, path, ['load input 0', 'store 0', 'load 0', 'store 0', 'load 1', 'store 1'])


def check_rejections(cli, path):
    for original, invalid, error in (
        ('store dst[target] result;', 'store left[x] result;', 'read-only'),
        ('store dst[target] result;', 'swap right[y] right[y];', 'read-only'),
        ('store dst[target] result;', 'swap dst[target] right[y];', 'read-only'),
        ('load right[y] into other;', 'load ghost[y] into other;', "unknown array 'ghost'"),
        ('load right[y] into other;', 'load right[x] into other;', 'checked for'),
        ('load right[y] into other;', 'load right[target] into other;', 'checked for'),
        ('store dst[target] result;', 'store dst[y] result;', 'checked for'),
    ):
        fixture(path, ADD_AT.replace(original, invalid))
        reject(cli, path, error)

    arrays = {'dst': [7], 'src': [8]}
    for args in ('dst, src', 'src, dst'):
        fixture(path, ADD_AT, source(arrays, f'addAt(dst, {args}, 0, 0, 0)'))
        reject(cli, path, "'dst' cannot be borrowed as both output and input")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with TemporaryDirectory() as directory:
        path = Path(directory) / 'case.v'
        for name in ('matrix', 'gather'):
            library = LIBRARY / f'{name}.vlib'
            example = library.with_suffix('.v')
            effect = invoke(cli, 'check', library)
            require('readers unchanged scratch 0' in effect, effect)
            actual = invoke(cli, 'trace', example)
            require(actual == example.with_suffix('.out').read_text(), actual)
            shutil.copyfile(library, path.with_name(library.name))
        check_matrix(cli, path)
        check_gather(cli, path)
        check_positions(cli, path)
        check_control(cli, path)
        check_two_writes(cli, path)
        check_rejections(cli, path)
    print('Indexed reader checks passed.')


if __name__ == '__main__':
    main()
