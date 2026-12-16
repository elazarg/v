#!/usr/bin/env -S python3 -B
"""Check counted paths against independent data, access and price oracles."""

import os
import random
import secrets

from bounded import fixture, trace
from explore import indexed
from indexed_inputs import check_call, source
from library_cases import cli_path, client_path
from loan import fixture as pool, reject
from selection_baseline import array_words, fields, trace_event
from shortlist import require


def check(lines, name, expected, capacity, reserved, spent):
    event, ledger = trace_event(lines, f'call {name}(data) -> ok ')
    require(array_words(event) == expected, event)
    require(fields(event) == dict(length=len(expected), capacity=capacity,
                                  reserved=reserved, spent=spent, returned=reserved - spent), event)
    actual = fields(ledger)
    require(actual['work'] == spent + 1 and actual['cells'] == capacity + 1, ledger)


def suppress(cli, path, words):
    capacity = fixture(path, 'use "suppress.vlib";', words, 'call suppressDuplicates(data);')
    n = len(words)
    first = {x: words.index(x) for x in set(words) if x}
    expected = [x if first.get(x) == i else 0 for i, x in enumerate(words)]
    accesses = []
    for i, x in enumerate(expected):
        accesses.append(f'load {i}')
        if x:
            for j, original in enumerate(words):
                accesses.append(f'load {j}')
                if x == original:
                    accesses.append(f'store {j}')
            accesses.append(f'store {i}')
    # Bind two words, set up the scan, pay six per outer visit.
    # Only first occurrences run the inner scan and restore their key.
    # Every nonzero input is cleared exactly once across all inner scans.
    base = 2 * 2 + 3 + n * (2 + 2 + 2)
    search = 3 + n * (2 + 4 + 2) + 3
    spent = base + len(first) * search + 3 * sum(bool(x) for x in words)
    reserved = base + n * (search + n * 3)
    check(trace(cli, path, accesses), 'suppressDuplicates', expected, capacity, reserved, spent)


PAIRS = '''
  fn duplicatePairs(mut array data) steps infer {
    let sample = 0;
    repeat 2 {
      for i in 0 .. len(data) / 2 {
        load data[2 * i] into sample;
        if sample { store data[2 * i + 1] sample; next; }
        break;
      }
      next;
    }
  }
'''


def pairs(cli, path, words):
    capacity = fixture(path, PAIRS, words, 'call duplicatePairs(data);')
    expected = words.copy()
    accesses = []
    # Setup and continuation of repeat, then a grouped loop per pass.
    base = 2 + 2 + 2 * (3 + 1)
    visit = 2 + 4 + 2  # control, load and branch
    store = 5 + 1 + 1
    spent = base
    for i in range(0, len(words) - 1, 2):
        accesses.append(f'load {i}')
        spent += 2 * visit
        if not words[i]:
            break
        expected[i + 1] = words[i]
        accesses.append(f'store {i + 1}')
        spent += 2 * store
    rate = (visit + store + 1) // 2
    check(trace(cli, path, accesses * 2), 'duplicatePairs', expected, capacity,
          base + 2 * rate * len(words), spent)


FILTER = '''
  fn removeKnown(mut array dst, array src) steps infer {
    let key = 0;
    let x = 0;
    for i in 0 .. len(dst) {
      load dst[i] into key;
      for j in 0 .. len(src) {
        load src[j] into x;
        if x == key { store dst[i] 0; break; }
      }
    }
  }
'''


def readers(cli, path, dst, src):
    args = dict(dst=dst, src=src)
    call = 'removeKnown(dst, src)'
    pool(path, FILTER, source(args, call), steps=50000, cells=100)
    expected = [0 if x in src else x for x in dst]
    n = len(dst) + len(src)
    scans = sum(src.index(x) + 1 if x in src else len(src) for x in dst)
    base = 2 * 2 + 3
    spent = base + 7 * len(dst) + 8 * scans + 3 * sum(x in src for x in dst)
    check_call(cli, path, args, call, expected, charge=(base + n * (7 + n * 11), spent))


GUARDED = """
  fn guarded(mut array data) steps infer {
    let pos = 1;
    if index saved = pos in data {
      for i in 0 .. len(data) {
        load data[i] into pos;
        if pos { store data[saved] pos; break; }
      }
      repeat 2 {
        load data[saved] into pos;
        store data[saved] pos + 1;
        next;
      }
    } else {
      for j in 0 .. len(data) { store data[j] 0; }
    }
  }
"""


def guarded(cli, path, words):
    capacity = fixture(path, GUARDED, words, 'call guarded(data);')
    expected = words.copy()
    accesses = []
    # Both arms pay for the local, probe and counted setup. A hit freezes
    # position one, even though the load overwrites the original offset.
    base = 2 + 2 + 3
    visit = 1 + 2 + 2 + 1  # live test, load, branch, decision
    store = 3
    increment = 2 + 2 * (2 + 5 + 1)  # setup, then load, add/store, next
    reserved = base + len(words) * (visit + store) + increment
    spent = base
    if len(words) > 1:
        for i, word in enumerate(words):
            accesses.append(f'load {i}')
            spent += visit
            if word:
                expected[1] = word
                accesses.append('store 1')
                spent += store
                break
        expected[1] = (expected[1] + 2) % (1 << 32)
        accesses.extend(['load 1', 'store 1'] * 2)
        spent += increment
    elif words:
        expected[0] = 0
        accesses.append('store 0')
        spent += 1 + store + 1
    check(trace(cli, path, accesses), 'guarded', expected, capacity, reserved, spent)


def specialization(cli, path, words, rng):
    # Fallthrough takes the straight-line compiler. Spelling out the
    # identical advance forces the general scoped compiler and its price.
    width = rng.randrange(1, 5)
    first = f'{width} * i'
    last = f'{first} + {width - 1}'
    ops = [
        f'load data[{first}] into x;',
        f'store data[{last}] delta(x);',
        f'swap data[{first}] data[{last}];',
        'set x = x + 1;',
    ]
    body = ' '.join(rng.choices(ops, k=rng.randrange(0, 10)))

    def run(decision):
        program = f"""
          fn delta(word x) returns word steps infer {{
            if x {{ return x - 1; }}
            return 0;
          }}
          fn edit(mut array data) returns word steps infer {{
            let x = 0;
            for i in 0 .. len(data) / {width} {{ {body} {decision} }}
            return x;
          }}
        """
        fixture(path, program, words, 'call edit(data);')
        return indexed(cli, path)

    flat, scoped = run(''), run('next;')
    require(flat == scoped, f'{path.read_text()}\nflat={flat}\nscoped={scoped}')


def controls(cli, path):
    for old, new, reason in [
        ('for i', 'for saved', 'shadows'),
        ('0; }', '0; } break;', "'break' requires an enclosing traversal"),
        ('next;\n      }', 'next;\n      } next;', "'next' requires an enclosing traversal"),
        ('next;', '', 'each visit must end'),
        ('next;', 'store data[i] 1; next;', 'checked on this path'),
        ('store data[j]', 'store data[saved]', 'checked on this path'),
    ]:
        pool(path, GUARDED.replace(old, new))
        reject(cli, path, reason)
    for old, new, reason in [
        ('for j', 'for i', 'shadows'),
        ('load src[j]', 'load src[i]', 'different array'),
        ('store dst[i]', 'store src[j]', 'read-only'),
        ('store dst[i]', 'store dst[i+1]', 'out of bounds'),
        ('store dst[i]', 'store dst[i-1]', 'underflow'),
        ('store dst[i] 0', 'store dst[i] j', "unknown word 'j'"),
        ('len(src)', 'len(src) / 0', 'positive'),
        ('load dst[i]', 'load src[j]', 'checked on this path'),
        ('break; }', 'break; } else { next; } set x = 0;', 'unreachable'),
    ]:
        pool(path, FILTER.replace(old, new))
        reject(cli, path, reason)
    pool(path, PAIRS.replace('2 * i + 1', '2 * i + 2'))
    reject(cli, path, 'out of bounds')
    pool(path, PAIRS.replace('next;\n    }', 'store data[i] 9; next;\n    }'))
    reject(cli, path, 'checked on this path')


if __name__ == '__main__':
    cli = cli_path(__doc__)
    seed = int(os.environ.get('V_TEST_SEED', secrets.randbits(63)))
    print(f'Counted path tests using V_TEST_SEED={seed}', flush=True)
    rng = random.Random(seed)
    alphabet = [0, 1, 2, 2**32 - 1, rng.getrandbits(32)]
    cases = [[], [1], [0, 0], [2**32 - 1, 0], [0, 1, 1, 2], [3, 0, 3, 4, 0], list(range(1, 9))]
    cases += [rng.choices(alphabet, k=rng.randrange(1, 14)) for _ in range(20)]
    with client_path('suppress') as client:
        for words, reader in zip(cases, reversed(cases)):
            suppress(cli, client, words)
            pairs(cli, client, words)
            guarded(cli, client, words)
            specialization(cli, client, words, rng)
            readers(cli, client, words, reader)
        controls(cli, client)
