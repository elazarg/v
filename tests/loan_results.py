#!/usr/bin/env -S python3 -B
"""Check scalar results of fixed-length loans in ownership functions."""

import argparse
from pathlib import Path
import shutil
import tempfile

from duplex import receipt
from loan import check_array, check_summary, fixture, reject, total
from shortlist import LIBRARY, ROOT, invoke, require


RADIX = 2 ** 32
WORD_MAX = RADIX - 1
MUTATING_LOAN = """
  own fn updateWithResult(array, word seed) returns array
  prove { grant <= 7*capacity + 28, extra_cells <= 0, frames <= 2; } {
    borrow bumpAndRead(seed) into observed;
    borrow applyCarry(observed, seed);
  }

  fn bumpAndRead(mut array buf, word amount) returns word steps at_most 20 {
    for first in buf {
      set first = first + amount;
      return first;
    }
    return amount;
  }

  fn applyCarry(mut array buf, word carry, word seed) steps infer {
    for item in buf { set item = item + carry + seed; }
  }
"""
CALLEES = """
  fn result(mut array buf, word k) returns word steps infer { return k; }
  fn discard(mut array buf, word k) steps infer {}
  fn grow(mut array buf, word k) returns word steps infer {
    try reserve buf else return;
    push buf k;
    return k;
  }
  fn stream(mut array buf, array input) steps infer {
    for x in input { emit buf x; }
  }
"""


def setup(words, *, spare=0):
    pushed = words + [0] * spare
    capacity = 1 << (len(pushed) - 1).bit_length() if pushed else 0
    return '\n'.join([
        '  array data;',
        *(f'  push data {word};' for word in pushed),
        *('  pop data;' for _ in range(spare)),
    ]), capacity


def check_signal(cli, path):
    decl = 'use "signal-review.vlib";'
    for words, ceiling, background, cancel in (
        ([], 0, 6, False),
        ([0], 1, WORD_MAX, False),
        ([0], 0, 6, False),
        ([5, 8, 9], 10, 6, False),
        ([10, 1, 2], 10, 6, False),
        ([5, 8, 10], 10, 6, False),
        ([2, WORD_MAX], WORD_MAX, 2, False),
        ([5, 8], 10, 6, True),
        ([5, 10], 10, 6, True),
    ):
        saturation = next((i for i, word in enumerate(words) if word >= ceiling), None)
        visited = len(words) if saturation is None else saturation + 1
        deliver = 'cancelSignalReview(review)' if cancel else f'finishSignalReview(review, {background})'
        prelude, capacity = setup(words)
        fixture(path, decl, f"""
{prelude}
  let review = call beginSignalReview(data, {ceiling});
  let data = call {deliver};
  drop data;
""", frames=2)
        checked = invoke(cli, 'check', path)
        require('linear SignalReview (opaque)' in checked and 'SignalReview.Saturated' not in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()

        # The full helper grant is gated before scanning. The refund can
        # cover the binding, test and wrap when the scan used fewer steps.
        spent = 11 + 6 * visited
        need = max(8 * len(words) + 8, spent)
        cells = capacity + 1
        receipt(lines, 'call beginSignalReview(', need=need, spent=spent,
                returned=need - spent, held=0, cells=cells, peak=cells)
        adjusted = not cancel and saturation is None
        cost = 10 * len(words) + 5 if adjusted else 2
        receipt(lines, f'call {deliver}', need=cost, spent=cost, returned=0,
                held=0, cells=cells, peak=cells)
        expected = [max(0, word - background) for word in words] if adjusted else words
        check_array(lines, 'drop data ', expected, capacity)

    fixture(path, decl + '''
        own fn forge(array) returns SignalReview { wrap SignalReview.Clean; }
    ''')
    reject(cli, path, "constructors of 'SignalReview' are private")
    fixture(path, decl + '''
        own fn peek(SignalReview) returns array { match { Clean {} Saturated {} } }
    ''')
    reject(cli, path, "constructors of 'SignalReview' are private")
    fixture(path, decl, '''
        array data; let review = call beginSignalReview(data, 10);
        push data 8;
    ''')
    reject(cli, path, "no live handle 'data'")


def check_checksum(cli, path):
    decl = 'use "checksum-repair.vlib";'
    for words, target, spare in (
        ([], 0, 0), ([], WORD_MAX, 1),
        ([0], WORD_MAX, 0), ([WORD_MAX, 1], 0, 0),
        ([WORD_MAX, 10, 12], 0, 0), ([10, WORD_MAX, 7], 3, 1),
        ([0, 0], 1, 3),
    ):
        prelude, capacity = setup(words, spare=spare)
        fixture(path, decl, f"""
{prelude}
  let data = call repairChecksum(data, {target});
  drop data;
""", cells=16, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        residual = (target - sum(words)) % RADIX
        baseline = 5 * len(words) + 8
        need = baseline + (9 if residual else 0)
        spent = baseline + ((9 if words else 3) if residual else 0)
        cells = capacity + 1
        receipt(lines, 'call repairChecksum(', need=need, spent=spent,
                returned=need - spent, held=0, cells=cells, peak=cells)
        expected = [(words[0] + residual) % RADIX, *words[1:]] if words else []
        check_array(lines, 'drop data ', expected, capacity)


def check_mutation_and_budget(cli, path):
    body = '''
        array data; push data 13;
        let data = call updateWithResult(data, 7);
        drop data;
    '''
    fixture(path, MUTATING_LOAN, body, cells=2, frames=2, steps=27)
    # Setup costs 3 steps. Keep the cleanup credit in the host until
    # after the call so the remaining draw can challenge the entry grant.
    source = path.read_text().replace('draw 27;', 'draw 26;').replace('drop data;', 'draw 1; drop data;')
    path.write_text(source)
    checked = check_summary(cli, path, cells=2, frames=2)
    require('verified grant <= 7*capacity + 28' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    # The helper mutates 13 to 20 and returns 20. Both the result and the
    # original word argument reach the same owner in the continuation.
    receipt(lines, 'call updateWithResult(', need=23, spent=23,
            returned=0, held=0, cells=2, peak=2)
    check_array(lines, 'drop data ', [47], 1)
    total(lines, free=0, work=27)

    path.write_text(source.replace('draw 26;', 'draw 25;').replace('draw 1;', 'draw 2;'))
    reject(cli, path, 'need 23 free steps, only 22 guaranteed')
    path.write_text(source.replace('frames 2 {', 'frames 1 {', 1))
    reject(cli, path, 'dispatch needs 2 frames, capacity 1')
    path.write_text(source.replace('7*capacity + 28', '7*capacity + 27'))
    reject(cli, path, 'grant: cannot prove')


def check_payload_bound(cli, path):
    # The original telemetry probe can now drive a real reservation.
    # The cap must survive either argument order and another local scope.
    source = """
  own fn expand(array, word limit, word sample) returns array
  prove { grant <= capacity + limit + 14, frames <= 2; } {
    borrow firstValue() into value;
    word count = min(value, limit);
    reserve count;
    match { ready { fill sample; } refused {} }
  }
  fn firstValue(mut array data) returns word steps infer {
    for x in data { return x; }
    return 0;
  }
"""
    for expr in ('min(value, limit)', 'min(limit, value)'):
        decl = source.replace('min(value, limit)', expr)
        for header, cells, expanded in [(0, 6, 0), (1, 6, 1), (WORD_MAX, 6, 3), (WORD_MAX, 5, 0)]:
            fixture(path, decl, f"""
  array data;
  push data {header};
  let data = call expand(data, 3, 42);
  drop data;
""", cells=cells, frames=2)
            summary = invoke(cli, 'check', path)
            require('extra_cells at_most max(2*capacity, capacity + limit)' in summary, summary)
            lines = invoke(cli, 'trace', path).splitlines()
            check_array(lines, 'drop data ', [header] + [42] * expanded, 1 + expanded)
    alias = source.replace('word count = min(value, limit);',
                           'word copy = value; word count = min(copy, limit);')
    fixture(path, alias.replace('limit + 14', 'limit + 16'))
    invoke(cli, 'check', path)
    fixture(path, source.replace('min(value, limit)', 'value'))
    reject(cli, path, 'grant: cannot prove')


def check_focused_result(cli, path):
    # A loan on one leaf updates exactly that leaf and feeds its result
    # to a different owner. No allocation fits while the pair is live.
    client = """
  own fn transferReading((array, array), array) returns ((array, array), array)
  prove { extra_cells <= 0, frames <= 2; } {
    borrow first.second.bumpAndRead(3) into value;
    borrow second.applyCarry(value, 1);
  }
"""
    body = """
  array witness; push witness 99;
  array source; push source 5;
  array dest; push dest 10;
  let ((witness, source), dest) = call transferReading((witness, source), dest);
  drop witness; drop source; drop dest;
"""
    fixture(path, client + MUTATING_LOAN, body, cells=6, frames=2)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop witness ', [99], 1)
    check_array(lines, 'drop source ', [8], 1)
    check_array(lines, 'drop dest ', [19], 1)
    explicit = client.replace('borrow second.applyCarry(value, 1);',
                              'second { borrow applyCarry(value, 1); }')
    fixture(path, explicit + MUTATING_LOAN, body, cells=6, frames=2)
    require(invoke(cli, 'trace', path).splitlines() == lines, lines)
    for target, error in [('first', "expected 'array'"),
                          ('second.first', 'require a pair of owners')]:
        fixture(path, client.replace('first.second', target) + MUTATING_LOAN)
        reject(cli, path, error)


def check_reverse(cli, path):
    source = (LIBRARY / 'backfill.vlib').read_text()
    for reference, samples, expected in (
        ([], [], []), ([], [0, 0], [23, 23]), ([9], [1, 0, 2], [1, 0, 2]),
        ([8, 0], [0, 0], [0, 0]), ([2, WORD_MAX], [0, 3, 0], [0, 3, WORD_MAX]),
    ):
        body = 'array ref; array data;\n'
        body += ''.join(f'push ref {w};' for w in reference)
        body += ''.join(f'push data {w};' for w in samples)
        body += 'let (ref, data) = call backfill(ref, data, 23); drop ref; drop data;'
        fixture(path, source, body, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        check_array(lines, 'drop ref ', reference, len(reference))
        check_array(lines, 'drop data ', expected, 4 if len(samples) == 3 else len(samples))


def check_rejections(cli, path):
    for owner, statements, error in (
        ('array', 'borrow result(k) into k;', "duplicate word 'k'"),
        ('array', 'word saved = k; borrow result(k) into saved;', "duplicate word 'saved'"),
        ('array', 'borrow result(k) into saved; word saved = k;', "duplicate word 'saved'"),
        ('array', 'borrow result(saved) into saved;', "unknown word 'saved'"),
        ('array', 'borrow result() into saved;', "'result' expects 1 word arguments, got 0"),
        ('array', 'borrow discard(k) into saved;', "'discard' does not return a word"),
        ('array', 'borrow grow(k) into saved;', "'grow' may grow"),
        ('array', 'borrow stream() into saved;', "'stream' is a stream helper"),
        ('array', 'borrow result(k) into saved; set saved = k;', 'an owned function statement'),
        ('array', 'if k == 0 { borrow result(k) into saved; } else {} borrow discard(saved);',
         "unknown word 'saved'"),
        ('(array, array)', 'borrow result(k) into saved;', "expected 'array', found '(array, array)'"),
        ('(array, array)', 'first { borrow result(k) into saved; } second { borrow discard(saved); }',
         "unknown word 'saved'"),
    ):
        fixture(path, f'own fn invalid({owner}, word k) returns {owner} {{ {statements} }}\n{CALLEES}')
        reject(cli, path, error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for library in ('signal-review.vlib', 'checksum-repair.vlib'):
            shutil.copy(LIBRARY / library, folder)
        path = folder / 'loan-result.v'
        check_signal(cli, path)
        check_checksum(cli, path)
        check_mutation_and_budget(cli, path)
        check_payload_bound(cli, path)
        check_focused_result(cli, path)
        check_reverse(cli, path)
        check_rejections(cli, path)
    print('Loan result checks passed.')


if __name__ == '__main__':
    main()
