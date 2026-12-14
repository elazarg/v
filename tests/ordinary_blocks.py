#!/usr/bin/env -S python3 -B
"""Check common continuations, exits, edit permissions and static word prices."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from loan import check_array, fixture, reject, total
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, invoke, require


def check_words(cli, path):
    # The private call costs five, binding costs one. The two subsequent
    # reads of the saved result cost one each, not five each.
    lib = path.with_suffix('.vlib')
    source = '''
      export squareNext;
      fn nextWord(word x) returns word steps infer { return x + 1; }
      fn squareNext(word x) returns word steps at_most 10 {
        let y = nextWord(x);
        return y * y;
      }
    '''
    lib.write_text(source)
    fixture(path, f'use "{lib.name}";', 'word x = squareNext(4); drop x;',
            steps=13, cells=1, frames=0)
    lines = invoke(cli, 'trace', path).splitlines()
    trace_event(lines, 'drop x value=25 ')
    total(lines, free=0, work=13)
    # Grouped locals also initialize left to right. A later initializer
    # reads the previous slot, even inside a pure helper with no pool frame.
    fixture(path, """
        fn grouped(word x) returns word steps at_most 10 {
          state pair { left = x + 1; right = pair.left + x; }
          return pair.right;
        }
    """, 'word x = grouped(7); drop x;', steps=13, cells=1, frames=0)
    lines = invoke(cli, 'trace', path).splitlines()
    trace_event(lines, 'drop x value=15 ')
    total(lines, free=0, work=13)
    for old, new, expected in (
        ('at_most 10', 'at_most 9', 'cannot prove 10 ≤ 9'),
        ('let y', 'let x', 'distinct local name'),
        ('nextWord(x)', 'nextWord(y)', "unknown word 'y'"),
        ('nextWord(x)', 'missing(x)', "unknown word function 'missing'"),
    ):
        fixture(path, source.replace('export squareNext;', '').replace(old, new))
        reject(cli, path, expected)
    candidate = path.with_name('candidate.vlib')
    candidate.write_text('fn squareNext(word a) returns word steps infer { return a; }')
    ok = invoke(cli, 'check', candidate, '--against', lib, 'squareNext')
    require('word body 2 ≤ 10 steps' in ok, ok)
    for decl, expected in (
        ('fn squareNext() returns word steps infer { return 1; }', 'expected 1 word parameters'),
        (source.replace('at_most 10', 'infer').replace('y * y', 'y * y + 1'), '12 ≤ 10'),
        (source.replace('export squareNext;', 'export nextWord;'), "no word function 'squareNext'"),
    ):
        candidate.write_text(decl)
        failure = invoke(cli, 'check', candidate, '--against', lib, 'squareNext', accept=False)
        require(expected in failure, failure)


def check_counters(cli, path):
    source = LIBRARY / 'counters.v'
    trace = invoke(cli, 'trace', source)
    require(trace == source.with_suffix('.out').read_text(), trace)
    lines = trace.splitlines()
    check_array(lines, 'drop counts ', [4294967292, 0, 3], 4)
    trace_event(lines, 'drop active value=2 ')
    # Probe first or check the amount first. These commute on values but
    # only one check runs on the short path, depending on the order.
    edits = '''
      load a[i] into value;
      store a[i] value + amount;
    '''
    for outer, inner, costs in (
        ('amount', 'index i = pos in a', (4, 6)),
        ('index i = pos in a', 'amount', (6, 4)),
    ):
        fn = f'''
          fn update(mut array a, word pos, word amount) steps infer {{
            let value = 0;
            if {outer} {{ if {inner} {{ {edits} }} }}
          }}
        '''
        fixture(path, fn, 'array a; push a 9; call update(a, 0, 0); '
                'call update(a, 1, 7); call update(a, 0, 2); drop a;')
        lines = invoke(cli, 'trace', path).splitlines()
        calls = [fields(line) for line in lines if line.startswith('call update(')]
        require(tuple(c['spent'] for c in calls[:2]) == costs, calls)
        check_array(lines, 'drop a ', [11], 1)


def check_exits(cli, path):
    decl = '''
      fn stop(mut array a, word x) returns word steps infer {
        for v in a {
          if v > x { set v = x; return v; }
          else { set v = v + 1; }
          set x = x + 1;
        }
        return 0;
      }
      fn choose(mut array a, word x) returns word steps infer {
        if x > 1 { return call stop(a, x); }
        else { if x { set x = 9; } }
        return x;
      }
    '''
    body = '''
      array a; push a 1; push a 8; push a 7;
      call choose(a, 1) then word first; drop first;
      call choose(a, 2) then word second; drop second;
      drop a;
    '''
    fixture(path, decl, body, frames=2)
    lines = invoke(cli, 'trace', path).splitlines()
    trace_event(lines, 'drop first value=9 ')
    trace_event(lines, 'drop second value=3 ')
    check_array(lines, 'drop a ', [2, 3, 7], 4)
    fixture(path, decl, body, frames=1)
    reject(cli, path, 'frames')
    fixture(path, """
      fn both(mut array a, word x) returns word steps infer {
        if x { return 2; } else { return 3; }
      }
    """, 'array a; call both(a, 0) then word result; drop result; drop a;')
    trace_event(invoke(cli, 'trace', path).splitlines(), 'drop result value=3 ')
    for block, error in (
        ('if x { return x; }', 'fall through'),
        ('if x { return x; } else { return 0; } return 1;', 'unreachable'),
        ('if x { return x; } else { return; }', 'expected a word'),
        ('if x { set z = 2; } return x;', "unknown word 'z'"),
        ('for v in a { if v { call bad(a, v) into x; } } return x;', 'cannot reborrow'),
    ):
        fixture(path, 'fn bad(mut array a, word x) returns word steps infer {' + block + '}')
        reject(cli, path, error)
    # The common suffix must not be expanded once per incoming path.
    chain = 'if x { set x = x + 1; } else { set x = 1; }' * 48
    fixture(path, 'fn chain(mut array a, word x) returns word steps infer {' + chain + 'return x;}',
            'array a; call chain(a, 1) then word v; drop v; drop a;')
    trace_event(invoke(cli, 'trace', path).splitlines(), 'drop v value=49 ')


def check_slots(cli, path):
    template = '''
      fn add(mut array a, word x) steps infer {
        if x > 10 { return; }
        try reserve a else return;
        BODY
      }
    '''
    def run(block, x, cells):
        fixture(path, template.replace('BODY', block),
                f'array a; call add(a, {x}) else {{}}; drop a;', cells=cells)
        return invoke(cli, 'trace', path).splitlines()

    branches = 'if x { push a x; } else { set x = 7; push a x; }'
    for x, cells, words, status, spent in (
        (12, 1, [], 'ok', 5), (4, 1, [], 'full', 6),
        (4, 2, [4], 'ok', 8), (0, 2, [7], 'ok', 10),
    ):
        lines = run(branches, x, cells)
        event, _ = trace_event(lines, f'call add(a, {x}) -> {status} ')
        require(fields(event)['spent'] == spent, event)
        check_array(lines, 'drop a ', words, len(words))
    # Only the arm with an unspent permission reaches the common push.
    early = 'if x { push a x; return; } push a x;'
    check_array(run(early, 4, 2), 'drop a ', [4], 1)
    check_array(run(early, 0, 2), 'drop a ', [0], 1)
    fixture(path, template.replace('BODY', early.replace('return;', '')))
    reject(cli, path, 'push requires a successful reserve')


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        for check in (check_words, check_counters, check_exits, check_slots):
            check(Path(sys.argv[1]), Path(tmp) / 'blocks.v')
    print('Local words, replacement prices, checked branches and shared exits passed.')
