#!/usr/bin/env -S python3 -B
"""Check resumable array walks, cancellation, and resource receipts through the CLI."""

import argparse
from pathlib import Path
import tempfile

from duplex import array_drop, receipt, reject
from shortlist import ROOT, invoke, require


FUNCTIONS = """
  exits State { Live(walk); Done(array); }

  own fn seed(array, word length) returns array {
    reserve length;
    match { ready { fill 0; } refused {} }
  }
  own fn begin(array) returns opening { start; }
  own fn accept(opening) returns State {
    match { ready { wrap State.Live; } refused { wrap State.Done; } }
  }
  own fn tick(walk, word delta) returns progress { advance x = x + delta; }
  own fn constant(walk) returns progress { advance x = 3; }
  own fn next(State, word delta) returns State {
    match {
      Live {
        call tick(delta);
        match { yielded { wrap State.Live; } done { wrap State.Done; } }
      }
      Done { wrap State.Done; }
    }
  }
  own fn close(State) returns array {
    match { Live { cancel; } Done {} }
  }
"""
WORD_MASK = (1 << 32) - 1
INPUT_WORDS = (WORD_MASK, 0, 17, WORD_MASK - 1, 9, 232)
DELTAS = (2, WORD_MASK, 11, 3, 0, 22)


def fixture(path, body, *, cells, extra='', steps=1024, draw=None):
    budget = steps if draw is None else draw
    path.write_text(
        f'pool steps {steps} cells {cells} slots 0 frames 2 {{\n'
        f'{FUNCTIONS}{extra}\n  draw {budget};\n{body}\n}}\n'
    )


def setup(words, capacity):
    return [
        'array buf;', f'let buf = call seed(buf, {capacity});',
        *('pop buf;' for _ in range(capacity - len(words))),
        *(f'write buf {index} {word};' for index, word in enumerate(words)),
        'let opened = call begin(buf);',
        'let p0 = call accept(opened);',
    ]


def check_walk(cli, path, length, visited, *, complete=False, capacity=None):
    capacity = length if capacity is None else capacity
    initial = [INPUT_WORDS[index % len(INPUT_WORDS)] for index in range(length)]
    deltas = [DELTAS[index % len(DELTAS)] for index in range(visited)]
    body = setup(initial, capacity)
    for index, delta in enumerate(deltas):
        body.append(f'let p{index + 1} = call next(p{index}, {delta});')
    state = f'p{visited}'
    if complete:
        # The advance at the end closes the position. A subsequent call on Done just forwards it.
        body.extend([f'let finished = call next({state}, 0);',
                     'let closed = call next(finished, 99);'])
        state = 'closed'
    body.extend([f'let buf = call close({state});', 'drop buf;'])
    array_cells = capacity + 1
    live_cells = array_cells + 1
    fixture(path, '\n'.join(body), cells=live_cells)

    checked = invoke(cli, 'check', path)
    frames = 2 if visited or complete else 1
    require(f'peak cells={live_cells} slots=0 frames={frames}' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call begin(', need=3, spent=2, returned=0, held=1,
            cells=live_cells, peak=live_cells)
    receipt(lines, 'call accept(', need=3, spent=3, returned=0, held=1,
            cells=live_cells, peak=live_cells)
    for index, delta in enumerate(deltas):
        receipt(lines, f'call next(p{index}, {delta})', need=12, spent=12, returned=0,
                held=1, cells=live_cells, peak=live_cells)
    if complete:
        receipt(lines, f'call next(p{visited}, 0)', need=6, spent=7, returned=0, held=0,
                cells=array_cells, peak=live_cells)
        receipt(lines, 'call next(finished, 99)', need=3, spent=3, returned=0, held=0,
                cells=array_cells, peak=array_cells)
    receipt(lines, 'call close(', need=2, spent=2 if complete else 3, returned=0,
            held=0, cells=array_cells, peak=array_cells if complete else live_cells)
    expected = [(word + delta) & WORD_MASK for word, delta in zip(initial, deltas)]
    array_drop(lines, 'buf', expected + initial[visited:], capacity)


def check_refusal(cli, path):
    initial = [WORD_MASK, 9, 2]
    body = setup(initial, len(initial))
    body.extend(['let state = call next(p0, 9);', 'let buf = call close(state);', 'drop buf;'])
    fixture(path, '\n'.join(body), cells=4)
    checked = invoke(cli, 'check', path)
    require('peak cells=4 slots=0 frames=1' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call begin(', need=3, spent=2, returned=1, held=0, cells=4, peak=4)
    receipt(lines, 'call next(p0, 9)', need=3, spent=3, returned=0, held=0, cells=4, peak=4)
    receipt(lines, 'call close(', need=2, spent=2, returned=0, held=0, cells=4, peak=4)
    array_drop(lines, 'buf', initial, len(initial))


def check_prices(cli, path):
    fixture(path, '', cells=0)
    checked = invoke(cli, 'check', path).splitlines()
    for price in (
        'begin(array) returns opening grant at_most 3 extra_cells at_most 1 frames 1',
        'tick(walk, word delta) returns progress grant at_most 8 extra_cells at_most 0 frames 1',
        'constant(walk) returns progress grant at_most 6 extra_cells at_most 0 frames 1',
        'next(State, word delta) returns State grant at_most 12 extra_cells at_most 0 frames 2',
        'close(State) returns array grant at_most 2 extra_cells at_most 0 frames 1',
    ):
        require(f'own {price}' in checked, f'missing price {price!r} in\n' + '\n'.join(checked))


def check_errors(cli, path):
    start = 'array buf; let opened = call begin(buf); let state = call accept(opened);'
    close = 'let buf = call close(state);'
    for body, error in (
        (f'{start} push buf 9;', "no live handle 'buf'"),
        (f'{start} let nextState = call next(state, 1); {close}', "no live handle 'state'"),
        (f'{start} {close} let again = call close(state);', "no live handle 'state'"),
        ('array buf; let opened = call begin(buf); drop opened;', "cannot drop 'opened'"),
        (f'{start} drop state;', "cannot drop 'state'"),
        (start, "pool exited with live handle 'state'"),
        (f'{start} let changed = call next(state, 4294967296);',
         'word literal 4294967296 exceeds 4294967295'),
    ):
        fixture(path, body, cells=2)
        reject(cli, path, error)

    for definition, error in (
        ('own fn shadow(walk, word x) returns progress { advance x = x; }',
         "walk element 'x' shadows a word parameter"),
        ('own fn forged(array) returns progress { wrap progress.done; }',
         'use advance to construct progress'),
        ('own fn refused(array) returns opening { wrap opening.refused; }',
         'use start to construct an opening'),
        ('own fn free(walk) returns progress { advance x = x + absent; }',
         "unknown word 'absent'"),
        ('own fn overflow(walk) returns progress { advance x = x + 4294967296; }',
         'word literal 4294967296 exceeds 4294967295'),
        ('own fn badArm(progress) returns array { '
         'match { yielded { cancel; } done { advance x = x + 1; } } }',
         "expected 'walk', found 'array'"),
    ):
        fixture(path, '', cells=0, extra=definition)
        reject(cli, path, error)

    # Cleanup has one prepaid credit. The call and the match still need two liquid steps.
    body = f'{start} {close} draw 1; drop buf;'
    fixture(path, body, cells=2, steps=10, draw=9)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call close(', need=2, spent=3, returned=0, held=0, cells=1, peak=2)
    require(lines[-1] == 'total host=0 free=0 work=10 burned=0', lines[-1])
    fixture(path, body, cells=2, steps=10, draw=8)
    reject(cli, path, 'need 2 free steps, only 1 guaranteed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'walk.v'
        check_prices(cli, path)
        for length in (*range(7), 16):
            for visited in range(length + 1):
                check_walk(cli, path, length, visited)
            check_walk(cli, path, length, length, complete=True)
        check_walk(cli, path, 3, 3, complete=True, capacity=6)
        check_refusal(cli, path)
        check_errors(cli, path)
    print('Resumable walk checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
