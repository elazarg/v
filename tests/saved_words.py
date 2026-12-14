#!/usr/bin/env -S python3 -B
"""Check saved words, their cleanup credits, and two resumable library algorithms."""

import argparse
from pathlib import Path
import shutil
import tempfile

from duplex import array_drop, receipt, reject
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


WORD_MAX = (1 << 32) - 1
CORE = """
  own fn stash(array, word value) returns (cell, array) { save value; }
  own fn restore(cell, array) returns array { take value; }
  own fn roundTrip(array) returns array { save 7; take value; }
"""


def fixture(path, declarations, body='', *, steps=500, draw=None, cells=7, frames=2):
    draw = steps if draw is None else draw
    path.write_text(
        f'pool steps {steps} cells {cells} slots 0 frames {frames} {{\n'
        f'{declarations}\n  draw {draw};\n{body}\n}}\n'
    )


def check_examples(cli):
    for name in ('word-walk', 'segmented-delta'):
        path = LIBRARY / f'{name}.v'
        summary = invoke(cli, 'check', path)
        require('peak cells=7 slots=0 frames=2' in summary, summary)
        trace = invoke(cli, 'trace', path)
        require(trace == path.with_suffix('.out').read_text(),
                f'{name} trace differed from its saved output\n{trace}')
        lines = trace.splitlines()
        if name == 'word-walk':
            array_drop(lines, 'data', [1, 26, 23], 4)
            array_drop(lines, 'builtin', [1, 26, 23], 4)
        else:
            array_drop(lines, 'samples', [WORD_MAX - 1, 5, 17, 4], 4)


def check_progress(cli, path):
    # Identical budgets. Only the second implementation can fail at zero space.
    declarations = """
own fn store(array) returns array
prove { grant <= 4, extra_cells <= 1, frames <= 1; } { BODY }
own fn direct(array) returns array { call store(); }
own fn viaContract(array) returns array { call contract store(); }
own fn guarded(array, word n) returns array {
  if n == 0 {} else { call viaContract(); }
}
own fn paired(array, array) returns (array, array) {
  first {} second { call direct(); }
}
"""
    note = '  progress may require free cells (save)'
    summaries = []
    for body in ('', 'save 7; take wordValue;'):
        defs = declarations.replace('BODY', body)
        run = 'array a; let a = call guarded(a, 1); drop a;'
        fixture(path, defs, run, cells=2, frames=3)
        checked = invoke(cli, 'check', path)
        rows = checked.split('\nown ')
        require(checked.count(note) == (5 if body else 0), checked)
        if body:
            require(all(note in row for row in rows if '(' in row and 'returns' in row), checked)
        summaries.append(checked[checked.index('own viaContract('):checked.index('own guarded(')]
                         .replace(note + '\n', ''))
        fixture(path, defs, run, cells=1, frames=3)
        if body:
            reject(cli, path, 'save requires one free cell')
        else:
            invoke(cli, 'check', path)
        # The annotation is conservative across alternatives.
        fixture(path, defs, run.replace('guarded(a, 1)', 'guarded(a, 0)'), cells=1, frames=3)
        invoke(cli, 'check', path)
    require(summaries[0] == summaries[1], summaries)


def check_receipts(cli, path):
    stash = 'array data; let (held, data) = call stash(data, 42);'
    restore = 'let data = call restore(held, data);'
    body = f'{stash} {restore} draw 3; array spare; drop spare; drop data;'
    fixture(path, CORE, body, cells=2, frames=1, steps=9, draw=6)
    checked = invoke(cli, 'check', path)
    require('stash(array, word value) returns (cell, array) grant at_most 4 '
            'extra_cells at_most 1 frames 1' in checked, checked)
    require('restore((cell, array)) returns array grant at_most 1 '
            'extra_cells at_most 0 frames 1' in checked, checked)
    require('peak cells=2 slots=0 frames=1' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call stash(', need=4, spent=3, returned=0, held=1, cells=2, peak=2)
    receipt(lines, 'call restore(', need=1, spent=2, returned=0, held=0, cells=1, peak=2)
    require(lines[-1] == 'total host=0 free=0 work=9 burned=0', lines[-1])

    for drawn, message in ((4, 'need 4 free steps, only 3 guaranteed'),
                           (5, 'need 1 free steps, only 0 guaranteed')):
        fixture(path, CORE, body, cells=2, steps=9, draw=drawn)
        reject(cli, path, message)

    # The saved word must fit even though the call gives back only the original array.
    body = 'array data; let data = call roundTrip(data); drop data;'
    fixture(path, CORE, body, cells=2, frames=1, steps=6)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call roundTrip(', need=4, spent=4, returned=0, held=0, cells=1, peak=2)
    require(lines[-1] == 'total host=0 free=0 work=6 burned=0', lines[-1])
    fixture(path, CORE, body, cells=1)
    reject(cli, path, 'save requires one free cell')

    fixture(path, 'use "segmented-delta.vlib";',
            'array data; let state = call startSegmentedDelta(data);', cells=2)
    reject(cli, path, 'save requires one free cell')


def check_reorder(cli, path):
    declarations = """
      own fn packWords(array, word seed) returns ((cell, array), cell) {
        word capped = min(seed, 100);
        save capped;
        save seed;
        reorder (original, (limited, data)) to ((limited, data), original);
      }
      own fn writeWords((cell, array), cell) returns array {
        reorder ((limited, data), original) to (limited, (original, data));
        take capped;
        take seed;
        borrow writeSavedWords(seed, capped);
      }
      fn writeSavedWords(mut array data, word seed, word capped) steps infer {
        if index first = 0 in data { store data[first] seed; } else {}
        if index second = 1 in data { store data[second] capped; } else {}
      }
    """
    for value in (0, 9, WORD_MAX):
        body = f"""
          array data; push data 1; push data 2;
          let ((capped, data), original) = call packWords(data, {value});
          let data = call writeWords((capped, data), original);
          drop data;
        """
        fixture(path, declarations, body, cells=5)
        lines = invoke(cli, 'trace', path).splitlines()
        _, packed = trace_event(lines, 'call packWords(')
        _, restored = trace_event(lines, 'call writeWords(')
        require(fields(packed)['held'] == 2 and fields(packed)['cells'] == 5, packed)
        require(fields(restored)['held'] == 0 and fields(restored)['cells'] == 3, restored)
        array_drop(lines, 'data', [value, min(value, 100)], 2)


def check_prefixes(cli, path):
    for library, owner, commands, multiplier in (
        ('word-walk', 'WordWalk', (2, 0, WORD_MAX, 4, 17, 1), 1),
        ('segmented-delta', 'SegmentedDelta', (0, 0, WORD_MAX, 0, 1, 0), 2),
    ):
        declarations = f'use "{library}.vlib";'
        for words in ([], [WORD_MAX], [8, 10, 3], [WORD_MAX - 1, 3, 17, 21]):
            length = len(words)
            capacity = 1 << (length - 1).bit_length() if length else 0
            cells = max(capacity + 1 + multiplier, 7 if length > 2 else 0)
            for count in range(length + 3):
                # Check cancellation at each prefix, the first miss, and the inert Done state.
                body = [
                    'array data;', *(f'push data {word};' for word in words),
                    f'let state0 = call start{owner}(data);',
                    *(f'let state{i+1} = call advance{owner}(state{i}, {arg});'
                      for i, arg in enumerate(commands[:count])),
                    f'let data = call finish{owner}(state{count});', 'drop data;',
                ]
                fixture(path, declarations, '\n'.join(body), cells=cells)
                lines = invoke(cli, 'trace', path).splitlines()
                expected = list(words)
                for i, arg in enumerate(commands[:count]):
                    _, ledger = trace_event(lines, f'call advance{owner}(state{i}, ')
                    held = multiplier if i < length else 0
                    require(fields(ledger)['held'] == held and
                            fields(ledger)['cells'] == capacity + 1 + held, ledger)
                    if i < length:
                        if owner == 'WordWalk':
                            expected[i] = (words[i] + arg) & WORD_MAX
                        else:
                            previous = words[i - 1] if i and arg == 0 else 0
                            expected[i] = (words[i] - previous) & WORD_MAX
                held = multiplier if count <= length else 0
                receipt(lines, f'call finish{owner}(', need=2, spent=2 + held,
                        returned=0, held=0, cells=capacity + 1, peak=capacity + 1 + held)
                array_drop(lines, 'data', expected, capacity)


def check_opaque(cli, path):
    declarations = """
      use "word-walk.vlib";
      own fn markWalk(WordWalk, word delta) returns (WordWalk, cell) {
        save delta;
        reorder (mark, state) to (state, mark);
      }
      own fn applyMark(WordWalk, cell) returns WordWalk {
        reorder (state, mark) to (mark, state);
        take delta;
        call advanceWordWalk(delta);
      }
    """
    body = """
      array data; push data 11;
      let state = call startWordWalk(data);
      let (state, pending) = call markWalk(state, 13);
      let state = call applyMark(state, pending);
      let data = call finishWordWalk(state);
      drop data;
    """
    fixture(path, declarations, body, cells=4, frames=3)
    checked = invoke(cli, 'check', path)
    require('linear WordWalk (opaque)' in checked and 'WordWalk.At ' not in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call markWalk(', need=5, spent=4, returned=0, held=2, cells=4, peak=4)
    _, ledger = trace_event(lines, 'call applyMark(')
    require(fields(ledger)['held'] == 1 and fields(ledger)['cells'] == 3, ledger)
    array_drop(lines, 'data', [24], 1)
    fixture(path, declarations, body, cells=3, frames=3)
    reject(cli, path, 'save requires one free cell')

    for invalid in (
        'own fn reveal(cell, WordWalk) returns array '
        '{ take marker; match { At { take position; } Done {} } }',
        'own fn reveal(cell, WordWalk) returns (cell, array) '
        '{ match second { At { second { take position; } } Done {} } }',
        'own fn forge(array) returns WordWalk { save 0; wrap WordWalk.At; }',
    ):
        fixture(path, declarations + invalid)
        reject(cli, path, "constructors of 'WordWalk' are private to its defining module")


def check_errors(cli, path):
    stash = 'array data; let (held, data) = call stash(data, 42);'
    for body, message in (
        (f'{stash} drop data;', "pool exited with live handle 'held'"),
        (f'{stash} drop held;', "cannot drop 'held'"),
        (f'{stash} let data = call restore(held, data); let again = call restore(held, data);',
         "no live handle 'held'"),
        ('array data; let all = call stash(data, 0);', 'expected a pair of owner handles'),
        ('array data; word held = 42; let data = call restore(held, data);',
         "expected an owner of type 'cell'"),
    ):
        fixture(path, CORE, body)
        reject(cli, path, message)

    for definition, message in (
        ('linear cell { Fake(array); }', "duplicate linear type 'cell'"),
        ('own fn bad(array) returns array { take value; }', 'take requires a leading cell'),
        ('own fn bad(cell) returns cell { take value; }', 'take requires a leading cell'),
        ('own fn bad(array, cell) returns array { take value; }', 'take requires a leading cell'),
        ('own fn bad(cell, array) returns array { take 1; }', 'a local word name'),
        ('own fn bad(array) returns (cell, array) { save missing; }', "unknown word 'missing'"),
        ('own fn bad(array) returns (cell, array) { save 4294967296; }', 'exceeds 4294967295'),
        ('own fn bad(array) returns (cell, array) { save 0 + 1; }', "';'"),
        ('own fn bad(cell, array, word value) returns array { take value; }',
         "duplicate word 'value'"),
        ('own fn bad(cell, array) returns array { word value = 0; take value; }',
         "duplicate word 'value'"),
        ('own fn bad(cell, array) returns array { take value; word value = 0; }',
         "duplicate word 'value'"),
        ('own fn bad(cell, array) returns array { take value; set value = 0; }',
         'an owned function statement'),
        ('own fn bad(cell, array) returns (cell, array) '
         '{ if 0 == 0 { take local; } else { take other; } save local; }',
         "unknown word 'local'"),
        ('own fn bad((cell, array), array) returns (array, (cell, array)) '
         '{ first { take local; } second { save local; } }', "unknown word 'local'"),
    ):
        fixture(path, definition)
        reject(cli, path, message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_examples(cli)
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for library in ('word-walk', 'segmented-delta'):
            shutil.copy(LIBRARY / f'{library}.vlib', folder)
        path = folder / 'saved-words.v'
        check_progress(cli, path)
        check_receipts(cli, path)
        check_reorder(cli, path)
        check_prefixes(cli, path)
        check_opaque(cli, path)
        check_errors(cli, path)
    print('Saved word checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
