#!/usr/bin/env -S python3 -B
"""Check scoped index edits, resumable calibration and their resource prices."""

import argparse
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from duplex import array_drop, reject
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


WORD_MAX = (1 << 32) - 1
PROBE = """
  fn probe(mut array data, word offset) returns word steps infer {
    let out = 0;
    if index i = offset + 1 in data {
      swap data[i] data[i];
      load data[i] into out;
    } else {
      set out = 7;
    }
    return out;
  }
"""


def fixture(path, declarations, body='', *, steps=100, draw=None, cells=7, frames=1):
    initial_draw = steps if draw is None else draw
    path.write_text(
        f'pool steps {steps} cells {cells} slots 0 frames {frames} {{\n'
        f'{declarations}\n  draw {initial_draw};\n{body}\n}}\n'
    )


def scalar_call(lines, signature, *, result, reserved, spent, words, capacity):
    event, ledger = trace_event(lines, f'call {signature} -> ok ')
    detail = fields(event)
    expected = dict(result=result, reserved=reserved, spent=spent, returned=reserved - spent,
                    length=len(words), capacity=capacity)
    require(detail == expected and array_words(event) == words, event)
    account = fields(ledger)
    require(account['work'] == spent + 1 and account['held'] == 0, ledger)
    require(account['cells'] == capacity + 1 and 'during' not in account, ledger)


def check_examples(cli):
    for name, frames, cells in [('network', 2, 7), ('channel-quota', 1, 10), ('resumable-calibration', 2, 12)]:
        path = LIBRARY / f'{name}.v'
        checked = invoke(cli, 'check', path)
        require(f'peak cells={cells} slots=0 frames={frames}' in checked, checked)
        expected = path.with_suffix('.out').read_text()
        actual = invoke(cli, 'trace', path)
        require(actual == expected, f'{name} trace differed from its saved output\n{actual}')


def check_bounds(cli, path):
    for offset, result, spent in ((WORD_MAX, 13, 16), (0, 7, 10)):
        # Keep the cleanup step with the host until after the grant check.
        body = f'array data; push data 13; call probe(data, {offset}); draw 1; drop data;'
        source = PROBE.replace('steps infer', 'steps at_most 16')
        fixture(path, source, body, steps=21, draw=20, cells=2)
        checked = invoke(cli, 'check', path)
        require('returns word steps at_most 16 frames 1 length n capacity unchanged' in checked,
                checked)
        require('peak cells=2 slots=0 frames=1' in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()
        diagnostic = subprocess.run([cli, 'trace-index', path], text=True, capture_output=True,
                                    check=True)
        require(diagnostic.stdout.splitlines() == lines, diagnostic.stdout)
        accesses = ['swap-left 0', 'swap-right 0', 'load 0'] if offset == WORD_MAX else []
        require(diagnostic.stderr.splitlines() == accesses, diagnostic.stderr)
        scalar_call(lines, f'probe(data, {offset})', result=result, reserved=16, spent=spent,
                    words=[13], capacity=1)
        require(lines[-1] == f'total host=0 free={16 - spent} work={5 + spent} burned=0', lines[-1])

        fixture(path, source, body.replace('draw 1;', 'draw 2;'), steps=21, draw=19, cells=2)
        reject(cli, path, 'need 17 free steps, only 16 guaranteed')
        fixture(path, source, body, steps=21, draw=20, cells=1)
        reject(cli, path, 'need 2 cells, capacity 1')
        fixture(path, source, body, steps=21, draw=20, cells=2, frames=0)
        reject(cli, path, 'needs 1 frames, capacity 0')

    fixture(path, PROBE.replace('steps infer', 'steps at_most 15'))
    reject(cli, path, 'estimate 16 exceeds limit 15')

    # Make the miss more expensive than the hit. The reservation must cover either arm.
    source = PROBE.replace('swap data[i] data[i];', '').replace('set out = 7;',
                                                               'set out = (offset + 1) * 3;')
    body = f"""
  array data;
  push data 13;
  push data 41;
  pop data;
  call probe(data, 0);
  call probe(data, {WORD_MAX});
  drop data;
"""
    fixture(path, source, body, cells=4)
    lines = invoke(cli, 'trace', path).splitlines()
    scalar_call(lines, 'probe(data, 0)', result=3, reserved=14, spent=14,
                words=[13], capacity=2)
    scalar_call(lines, f'probe(data, {WORD_MAX})', result=13, reserved=14, spent=10,
                words=[13], capacity=2)
    fixture(path, source.replace('steps infer', 'steps at_most 13'))
    reject(cli, path, 'estimate 14 exceeds limit 13')


def check_captured_address(cli, path):
    source = """
  fn writeThenRead(mut array data, word offset) returns word steps infer {
    let value = 0;
    if index i = offset in data {
      set offset = offset + 1;
      store data[i] 17;
    } else {}
    if index i = offset in data {
      load data[i] into value;
    } else {}
    return value;
  }
"""
    fixture(path, source, '''
  array data;
  push data 11;
  push data 13;
  call writeThenRead(data, 0);
  call writeThenRead(data, 2);
  drop data;
''', cells=4)
    lines = invoke(cli, 'trace', path).splitlines()
    scalar_call(lines, 'writeThenRead(data, 0)', result=13, reserved=17, spent=17,
                words=[17, 13], capacity=2)
    scalar_call(lines, 'writeThenRead(data, 2)', result=0, reserved=17, spent=8,
                words=[17, 13], capacity=2)


def check_quota(cli, path):
    decl = 'use "channel-quota.vlib";'
    for starting, requests in (
        ([], [(0, 0), (WORD_MAX, 12)]),
        ([0], [(0, 0), (0, 1), (1, 0)]),
        ([WORD_MAX, 4, 7], [(2, 4), (1, 5), (0, WORD_MAX), (2, 3), (3, 0)]),
    ):
        for channel, amount in requests:
            body = '\n'.join([
                'array data;', *(f'push data {word};' for word in starting),
                f'call debitChannel(data, {channel}, {amount});', 'drop data;',
            ])
            fixture(path, decl, body)
            lines = invoke(cli, 'trace', path).splitlines()
            present = channel < len(starting)
            accepted = present and amount <= starting[channel]
            expected = list(starting)
            if accepted:
                expected[channel] -= amount
            capacity = 1 << (len(starting) - 1).bit_length() if starting else 0
            scalar_call(lines, f'debitChannel(data, {channel}, {amount})',
                        result=int(accepted), reserved=24, spent=24 if present else 10,
                        words=expected, capacity=capacity)
            array_drop(lines, 'data', expected, capacity)
            starting = expected


def check_calibration(cli, path):
    decl = 'use "resumable-calibration.vlib";'
    for readings, start, backgrounds in (
        (None, 0, (4,)),
        ([], 1, (4,)),
        ([15], 1, (15, 10)),
        ([33, 1], 2, (5, 7, 8)),
        ([33, 27, WORD_MAX], 1, (5, 7, 8)),
        ([3, 9, 7, 1], 0, (8,)),
        ([3, 9, 7, 1], 5, (8, 2)),
        ([3, 9, 7, 1], WORD_MAX, (8, 2)),
    ):
        words = [91, *readings] if readings is not None else []
        body = '\n'.join([
            'array data;', *(f'push data {word};' for word in words),
            f'let review = call beginCalibration(data, {start});',
            *(f'let review = call calibrateNext(review, {background});' for background in backgrounds),
            'let data = call finishCalibration(review);', 'drop data;',
        ])
        fixture(path, decl, body, steps=200, cells=13, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        if words:
            cursor = start
            for background in backgrounds:
                if 0 < cursor < len(words):
                    words[cursor] = max(0, words[cursor] - background)
                    cursor += 1
                else:
                    cursor = 0
            words[0] = cursor
        capacity = 1 << (len(words) - 1).bit_length() if words else 0
        array_drop(lines, 'data', words, capacity)

    library = path.with_name('resumable-calibration.vlib')
    source = library.read_text()
    library.write_text(source.replace('grant <= 51', 'grant <= 50'))
    fixture(path, decl, frames=2)
    reject(cli, path, 'grant: cannot prove')


def check_network(cli, path):
    # Each comparator requires both positions before accessing either.
    shutil.copy(LIBRARY / 'network.vlib', path.parent)
    source = 'use "network.vlib";'
    for n in range(4):
        for data in product([0, 1, WORD_MAX], repeat=n):
            words = [*data, 13] if n == 3 else list(data)
            body = ['array data;', *(f'push data {x};' for x in words),
                    'call sortPrefix3(data);', 'drop data;']
            fixture(path, source, '\n'.join(body), steps=128, frames=2)
            lines = invoke(cli, 'trace', path).splitlines()
            event, _ = trace_event(lines, 'call sortPrefix3(data) -> ok ')
            require(array_words(event) == sorted(data) + words[3:], event)
            # No comparisons for n < 2. A swap costs six per inversion.
            swaps = sum(x > y for i, x in enumerate(data) for y in data[i+1:])
            spent = [27, 31, 49, 57][n] + 6 * swaps
            detail = fields(event)
            require(detail['reserved'] == 75 and detail['spent'] == spent
                    and detail['returned'] == 75 - spent, event)


def check_rejoin(cli, path):
    # A miss has no address of its own. It can check a fallback, and
    # the next statement can read the result while retaining the outer i.
    decl = """
      fn copyOrZero(mut array data, word x) steps infer {
        let value = 0;
        if index i = 0 in data {
          if index j = x in data { load data[j] into value; }
          else { if index j = 1 in data { load data[j] into value; } }
          store data[i] value;
        }
      }
    """
    for words, x, result in [([], 1, []), ([5], 1, [0]), ([5, 3], 2, [3, 3]),
                              ([5, 3], 0, [5, 3]), ([5, 3, 7], 2, [7, 3, 7])]:
        body = ['array data;', *(f'push data {v};' for v in words),
                f'call copyOrZero(data, {x});', 'drop data;']
        fixture(path, decl, '\n'.join(body))
        lines = invoke(cli, 'trace', path).splitlines()
        event, _ = trace_event(lines, 'call copyOrZero(')
        require(array_words(event) == result, event)

    # A linear source with many joins must not expand into 2^40 paths.
    tests = 'if x { set x = x + 1; } ' * 40
    chain = f"""
      fn chain(mut array data, word x) steps infer {{
        if index i = 0 in data {{ {tests} store data[i] x; }}
      }}
    """
    fixture(path, chain, 'array data; push data 0; call chain(data, 1); drop data;', steps=300)
    lines = invoke(cli, 'trace', path).splitlines()
    event, _ = trace_event(lines, 'call chain(')
    require(array_words(event) == [41] and fields(event)['spent'] == 245, event)


def check_rejections(cli, path):
    for old, new, error in (
        ('offset + 1', 'missing', "unknown word 'missing'"),
        ('offset + 1', '4294967296', 'word literal 4294967296 exceeds 4294967295'),
        ('in data {', 'in other {', "'other' is not the borrowed array 'data'"),
        ('index i =', 'index out =', "index cursor 'out' shadows a parameter"),
        ('data[i] into out;', 'data[offset] into out;', "'offset' is not an index checked"),
        ('data[i] into out;', 'data[i + 0] into out;', "name bound by 'if index'"),
        ('data[i] into out;', 'data[i] into i;', "unknown word 'i'"),
        ('data[i] into out;', 'other[i] into out;', "'other' is not the borrowed array 'data'"),
        ('data[i] data[i];', 'data[i] data[0];', "name bound by 'if index'"),
        ('set out = 7;', 'load data[i] into out;', "'i' is not an index checked"),
        ('set out = 7;', 'store data[0] out;', "name bound by 'if index'"),
        ('return out;', 'return i;', "unknown word 'i'"),
        ('swap data[i] data[i];', 'push data out;', 'an indexed operation'),
        ('set out = 7;', 'next;', "'next' requires an enclosing traversal"),
        ('set out = 7;', 'break;', "'break' requires an enclosing traversal"),
        ('set out = 7;', 'if index j = offset in data {} load data[j] into out;',
         "'j' is not an index checked"),
        ('swap data[i] data[i];', 'if index i = offset in data {}', 'shadows an existing index'),
    ):
        fixture(path, PROBE.replace(old, new))
        reject(cli, path, error)

    fixture(path, PROBE.replace('    if index', '    for word in data { if index')
            .replace('    return out;', '    } return out;'))
    reject(cli, path, 'cannot check an index while an array element is live')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_examples(cli)
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for library in ('channel-quota.vlib', 'resumable-calibration.vlib'):
            shutil.copy(LIBRARY / library, folder)
        path = folder / 'checked-index.v'
        check_bounds(cli, path)
        check_captured_address(cli, path)
        check_quota(cli, path)
        check_calibration(cli, path)
        check_network(cli, path)
        check_rejoin(cli, path)
        check_rejections(cli, path)
    print('Checked index checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
