#!/usr/bin/env -S python3 -B
"""Check helper visibility and borrow boundaries inside checked positions."""

from bounded import trace
from indexed_inputs import check_call, source
from library_cases import cli_path, client_path
from loan import check_array, check_summary, fixture, reject
from selection_baseline import fields, trace_event
from shortlist import require


LEFT = '''
  fn markLeft(mut array dst) steps infer {
    if index i = 0 in dst { call put(dst, offset(1)); }
  }
'''
RIGHT = '''
  fn markRight(mut array dst, array src) returns word steps infer {
    let x = 0;
    repeat 1 {
      if index origin = 0 in src {
        repeat 2 {
          load src[origin] into x;
          call put(dst, offset(x));
          next;
        }
        load src[origin] into x;
      }
      next;
    }
    return x;
  }
'''


def libraries(cli, path):
    # Both the scalar argument and the array callee have a private namesake.
    for name, add, extra, body in [('Left', 2, 3, LEFT), ('Right', 10, 20, RIGHT)]:
        path.with_name(name + '.vlib').write_text(f'''
          export mark{name};
          fn offset(word x) returns word steps infer {{ return x + {add}; }}
          fn put(mut array a, word x) steps infer {{
            if index i = 0 in a {{ store a[i] x + {extra}; }}
          }}
          {body}
        ''')
    imports = 'use "Left.vlib"; use "Right.vlib";'
    fixture(path, imports, '''
      array dst; push dst 0; array src; push src 7;
      call markLeft(dst);
      call markRight(dst, src);
      drop dst; drop src;
    ''', cells=4, frames=2)
    # The outer reader position remains usable after both destination calls.
    check_summary(cli, path, 4, 2)
    lines = trace(cli, path, ['store 0', 'load src 0', 'store 0', 'load src 0', 'store 0', 'load src 0'])
    check_array(lines, 'call markLeft(dst)', [6], 1)
    left, _ = trace_event(lines, 'call markLeft(dst)')
    right, _ = trace_event(lines, 'call markRight(dst, src)')
    # offset costs 5 including its argument, put costs 7, dispatch adds 1.
    require(fields(left)['spent'] == 2 + 13, left)
    # Outside the visits, six two-step operations and the outer next cost 13.
    require(fields(right)['result'] == 7 and fields(right)['spent'] == 13 + 2 * (2 + 13 + 1), right)
    check_array(lines, 'drop dst ', [37], 1)
    check_array(lines, 'drop src ', [7], 1)

    fixture(path, imports, 'array a; call markRight(a, a); drop a;')
    reject(cli, path, 'cannot be borrowed as both output and input')
    fixture(path, imports, 'array a; call put(a, 1); drop a;')
    reject(cli, path, "unknown array function 'put'")

    # A sibling import cannot supply a missing dependency in an unvisited arm.
    path.with_name('helper.vlib').write_text('fn put(mut array a, word x) steps infer {}')
    path.with_name('leak.vlib').write_text('''
      fn leak(mut array a) steps infer {
        repeat 0 { if index i = 0 in a {} else { call put(a, 1); } next; }
      }
    ''')
    fixture(path, 'use "helper.vlib"; use "leak.vlib";')
    reject(cli, path, "array function 'put' is not visible")


def unequal_lengths(cli, path):
    program = '''
      fn bump(mut array dst) steps infer {
        for x in dst { set x = x + 1; }
      }
      fn rounds(mut array dst, array src) steps infer {
        repeat len(src) { call bump(dst); next; }
      }
    '''
    # Setup costs 2. Each round pays dispatch, 5*d + 1 for bump and next.
    # The public grant substitutes d + s for both the scan and visit counts.
    for d, s in [(2, 3), (3, 2), (0, 5), (5, 0)]:
        n = d + s
        arrays = {'dst': list(range(d)), 'src': [9] * s}
        call = 'rounds(dst, src)'
        fixture(path, program, source(arrays, call), cells=16, frames=2)
        check_call(cli, path, arrays, call, list(range(s, s + d)),
                   charge=(2 + n * (5 * n + 3), 2 + s * (5 * d + 3)))


def reserved_slot(cli, path):
    program = '''
      fn put(mut array a, word value) steps infer {
        if index i = 0 in a { store a[i] value; }
      }
      fn update(mut array a) steps infer {
        let saved = 0;
        try reserve a else return;
        if index i = 0 in a {
          call put(a, 7);
          load a[i] into saved;
        }
        push a saved;
      }
    '''
    body = 'array a; push a 3; call update(a) else {}; drop a;'
    # A failed reserve prevents every edit. On success the caller can
    # still use the slot after the helper and the retained indexed load.
    for cells, status, accesses, words, spent in [
        (3, 'full', [], [3], 4),
        (4, 'ok', ['store 0', 'load 0'], [7, 7], 16),
    ]:
        fixture(path, program, body, cells=cells, frames=2)
        lines = trace(cli, path, accesses)
        event, _ = trace_event(lines, f'call update(a) -> {status} ')
        require(fields(event) == dict(reserved=16, spent=spent, returned=16-spent,
                                      length=len(words), capacity=len(words)), event)
        check_array(lines, 'drop a ', words, len(words))


def counted_calls(cli, path):
    fixture(path, """
      fn put(mut array a, word x) steps infer {
        if index i = 0 in a { store a[i] x; }
      }
      fn edit(mut array dst) steps infer {
        for i in 0 .. len(dst) {
          call put(dst, 3);
          store dst[i] 1;
        }
      }
    """, "array dst; push dst 0; push dst 0; call edit(dst); drop dst;", frames=2)
    check_summary(cli, path, 4, 2)
    lines = trace(cli, path, ['store 0', 'store 0', 'store 0', 'store 1'])
    check_array(lines, 'call edit(dst)', [3, 1], 2)


def invalid_calls(cli, path):
    helpers = '''
      fn put(mut array a, word x) steps infer {}
      fn read(mut array a) returns word steps infer { return 0; }
      fn append(mut array a) steps infer { try reserve a else return; push a 7; }
    '''
    for call, reason in [
        ('call edit(dst);', "unknown array function 'edit'"),
        ('call put(dst);', "expects 1 word"),
        ('call put(dst, i);', "unknown word 'i'"),
        ('call read(dst) into i;', "unknown word 'i'"),
        ('call read(dst);', 'returns a word'),
        ('call put(dst, 0) into x;', 'does not return a word'),
        ('call put(dst, 0)', "expected ';'"),
        ('call append(dst);', 'may grow or fail'),
        ('try call append(dst) else return;', 'an indexed operation'),
    ]:
        fixture(path, helpers + f'''
          fn edit(mut array dst) steps infer {{
            let x = 0;
            if index i = 0 in dst {{ {call} }}
          }}
        ''')
        reject(cli, path, reason)
    fixture(path, helpers + RIGHT.replace('call put(dst, offset(x));', 'call put(src, x);'))
    reject(cli, path, 'read-only')

    for loop, reason in [
        ('descend i in dst { call put(dst, 0); break; }', 'fixed calls require a checked'),
        ('repeat len(dst) prove { amortize x by 1; } { call put(dst, 0); next; }',
         'found no advancing path'),
    ]:
        fixture(path, helpers + f'fn edit(mut array dst) steps infer {{ let x = 0; {loop} }}')
        reject(cli, path, reason)


if __name__ == '__main__':
    checker = cli_path(__doc__)
    with client_path() as client:
        libraries(checker, client)
        unequal_lengths(checker, client)
        reserved_slot(checker, client)
        counted_calls(checker, client)
        invalid_calls(checker, client)
    print('Checked calls respected private helpers, word scope and shared readers.')
