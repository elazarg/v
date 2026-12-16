#!/usr/bin/env -S python3 -B
"""Exercise nested repeat visits, their checked scopes, and their prices."""

import argparse
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from bounded import WORD_MAX, fixture, trace
from loan import reject
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


MARK = '''
fn markVisits(mut array data) steps infer {
  let offset = 0;
  let count = 0;
  repeat len(data) {
    if index target = offset in data {
      set offset = offset + 1;
      repeat bits(len(data)) {
        repeat 1 {
          set count = count + 1;
          store data[target] count;
          next;
        }
        next;
      }
      store data[target] count;
      next;
    } else { break; }
  }
}
'''


def check_call(lines, function, words, capacity, reserved, spent):
    event, ledger = trace_event(lines, f'call {function}(data) -> ok ')
    require(fields(event) == dict(reserved=reserved, spent=spent, returned=reserved - spent,
                                  length=len(words), capacity=capacity), event)
    require(array_words(event) == words, event)
    usage = fields(ledger)
    require(usage['work'] == spent + 1 and usage['cells'] == capacity + 1, ledger)
    require(usage.get('during', usage['cells']) == capacity + 1, ledger)


def selection_reference(words):
    data = list(words)
    accesses = []
    comparisons = improvements = swaps = 0
    for left in range(len(data)):
        minimum = left
        accesses.append(f'load {left}')
        for right in range(left + 1, len(data)):
            accesses.append(f'load {right}')
            comparisons += 1
            if data[right] < data[minimum]:
                minimum = right
                improvements += 1
        if minimum != left:
            accesses.extend((f'swap-left {left}', f'swap-right {minimum}'))
            swaps += 1
            data[left], data[minimum] = data[minimum], data[left]
    # A round costs 19 outside the inner visits and 15 for the final miss.
    # Updating the minimum costs four. Checking it again and swapping costs eight.
    spent = 12 + 34 * len(data) + 17 * comparisons + 4 * improvements + 8 * swaps
    return accesses, spent


def check_sort(cli, path):
    library = LIBRARY / 'selection-sort.vlib'
    example = library.with_suffix('.v')
    invoke(cli, 'check', library)
    actual = invoke(cli, 'trace', example)
    require(actual == example.with_suffix('.out').read_text(), actual)
    rejected = invoke(cli, 'check', example, '--draw', '699', accept=False)
    require('need 683 free steps, only 682 guaranteed' in rejected, rejected)

    shutil.copyfile(library, path.with_name(library.name))
    for words, spare in (
        ([], 0),
        ([], 3),
        ([WORD_MAX], 2),
        ([0, 0, 0, 0], 0),
        ([8, WORD_MAX, 2, 8, 0], 1),
        (list(range(9)), 0),
        (list(range(16, -1, -1)), 0),
    ):
        capacity = fixture(path, '  use "selection-sort.vlib";', words,
                           'call selectionSort(data);', spare=spare)
        accesses, spent = selection_reference(words)
        length = len(words)
        reserved = 12 + 19 * length + 23 * length * length
        check_call(trace(cli, path, accesses), 'selectionSort', sorted(words),
                   capacity, reserved, spent)


def check_exhaustion(cli, path):
    zero = MARK.replace('repeat bits(len(data))', 'repeat 0')
    for length, spare in ((0, 3), (1, 0), (2, 3), (7, 0), (8, 1), (9, 0)):
        for declarations, visits in ((MARK, max(1, length.bit_length())), (zero, 0)):
            words = [WORD_MAX] * length
            capacity = fixture(path, declarations, words, 'call markVisits(data);', spare=spare)
            accesses = [f'store {index}' for index in range(length) for _ in range(visits + 1)]
            expected = [count * visits for count in range(1, length + 1)]
            charge = 6 + length * (12 + 11 * visits)
            check_call(trace(cli, path, accesses), 'markVisits', expected, capacity, charge, charge)


def check_rejections(cli, path):
    missing = "each visit must end in 'next' or 'break'"
    for body, error in (
        ('repeat 1 { repeat 1 { break; } }', missing),
        ('repeat 1 { repeat 1 { if x == 0 { next; } } next; }', missing),
        ('repeat 1 { repeat 0 { set x = 1; } next; }', missing),
        ('repeat 1 { repeat len(other) { break; } next; }', 'is not the borrowed array'),
        ('repeat 1 { repeat x { break; } next; }', 'a literal, len(array) or bits(len(array))'),
        ('repeat 1 { repeat 1 { next i; } next; }', "expected ';'"),
        ('repeat 1 { repeat 1 { break; set x = 0; } next; }', "expected '}'"),
        ('repeat 1 { repeat 1 { if x == 0 { next; } else { break; } set x = 1; } next; }',
         'unreachable statement after both arms leave the visit'),
        ('repeat 1 { if x == 0 { next; } else { break; } repeat 1 { break; } next; }',
         'unreachable statement after both arms leave the visit'),
        ('repeat 1 { repeat 1 { if index inside = x in data { next; } else { break; } } '
         'load data[inside] into x; next; }', "'inside' is not an index checked"),
        ('repeat 1 { if index outer = x in data { '
         'repeat 1 { if index outer = x in data { next; } else { break; } } '
         'next; } else { break; } }', "index 'outer' shadows an existing index"),
        ('repeat 1 { repeat 1 { call helper(data); next; } next; }', "unknown array function 'helper'"),
        ('repeat 1 { repeat 1 { push data x; next; } next; }', 'an indexed operation'),
        ('repeat 1 { repeat 1 { return; } next; }', 'an indexed operation'),
        ('descend cursor in data { repeat 1 { break; } break; }', 'nested repeat requires a bounded visit'),
    ):
        fixture(path, f'fn bad(mut array data, word x) steps infer {{ {body} }}', [], '')
        reject(cli, path, error)


def check_deep_price(cli, path):
    # At each level, setup costs two. Every visit runs the inner loop
    # and pays one more step to continue. Build the coefficients directly.
    depth = 512
    path = path.with_suffix('.vlib')
    path.write_text('fn nested(mut array data) steps infer {\n' +
                    'repeat bits(len(data)) {\n' * depth + 'next; }\n' * depth + '}\n')
    coefficients = [0]
    for _ in range(depth):
        coefficients[0] += 1
        coefficients.insert(0, 2)
    report = invoke(cli, 'check', path)
    price = report.split('steps at_most ')[1].split(' frames ')[0]
    terms = price.split(' + ')
    require(len(terms) == len(coefficients), f'wrong term count at depth {depth}')
    for degree, (coefficient, term) in enumerate(zip(coefficients, reversed(terms))):
        factors = ([] if coefficient == 1 else [str(coefficient)]) + ['bits(n)'] * degree
        require(term == '*'.join(factors), f'wrong coefficient or factors at degree {degree}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with TemporaryDirectory() as directory:
        path = Path(directory) / 'case.v'
        check_sort(cli, path)
        check_exhaustion(cli, path)
        check_rejections(cli, path)
        check_deep_price(cli, path)
    print('Nested visits, selection sort, and checked scope tests passed.')


if __name__ == '__main__':
    main()
