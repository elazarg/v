#!/usr/bin/env -S python3 -B
"""Check successful word bindings on preallocated stream loans."""

import argparse
from pathlib import Path
import tempfile

from duplex import receipt
from loan import check_array, check_summary, fixture, reject, total
from selection_baseline import fields, trace_event
from saved_words import owner_summary
from shortlist import LIBRARY, ROOT, invoke, require


ZERO_READINGS = [8, 4294967248]
HELPERS = '''
  fn appendReading(mut array dst, word reading) steps infer {
    try reserve dst else return;
    push dst reading;
  }
  fn stamp(mut array report, word value) steps infer {
    for item in report { set item = value; return; }
  }
  fn checksum(mut array dst) returns word steps infer {
    let sum = 0;
    for reading in dst { set sum = sum + reading; }
    return sum;
  }
  fn copyReadings(mut array dst, array src, word offset) returns word steps infer {
    for reading in src { call appendReading(dst, reading + offset); }
    return call checksum(dst);
  }
'''
NESTED = '''
  own fn record((array, (array, array)), array, word offset)
      returns ((array, (array, array)), array) {
    borrow first.second.copyReadings(offset) then word sum {
      borrow first.first.stamp(sum);
    } else {
      borrow first.first.stamp(99);
    };
  }
'''
CAPPED = '''
  fn skip(mut array dst) steps infer {}
  fn copyCapped(mut array dst, array src, word limit) returns word steps infer {
    for reading in src {
      if len(dst) < limit { call appendReading(dst, reading); }
      else { call skip(dst); }
    }
    return call checksum(dst);
  }
  contract fn copyPublic(mut array dst, array src, word maxSize) returns word
    steps at_most 20*n + 100 frames 3 append capped maxSize on full steps at_most 4 = copyCapped;
  own fn retry((array, array), array, word limit) returns ((array, array), array) {
    borrow first.copyPublic(limit) then word sum {
      borrow second.stamp(sum);
    } else {
      borrow first.copyPublic(1) then word sum {
        borrow second.stamp(sum);
      } else {};
    };
  }
'''


def prepare(readings):
    return f'''
      array dst; push dst 40;
      array src; push src {readings[0]}; push src {readings[1]};
      array report; push report 81;
    '''


def check_nested(cli, path):
    for cells, readings, offset, result in (
        (11, ZERO_READINGS, 0, None),
        (12, ZERO_READINGS, 0, 0),
        (12, [8, 13], 3, 67),
    ):
        accepted = result is not None
        dst = [40] + ([reading + offset for reading in readings] if accepted else [])
        mark = result if accepted else 99
        setup = prepare(readings) + 'array untouched; push untouched 71;'
        body = setup + f'''
          let ((report, (dst, src)), untouched) =
            call record((report, (dst, src)), untouched, {offset});
          drop dst; drop src; drop report; drop untouched;
        '''
        # The bare loan discards its checksum. Use the expected literal in
        # its success arm to compare costs with the success-only binding.
        plain = f'''
          own fn record((array, (array, array)), array, word offset)
              returns ((array, (array, array)), array) {{
            borrow first.second.copyReadings(offset);
            first {{
              match second {{
                ok {{ borrow first.stamp({mark}); }}
                full {{ borrow first.stamp(99); }}
              }}
            }}
          }}
        '''
        for owner, binding in ((plain, 0), (NESTED, int(accepted))):
            peak = 12 if accepted else 9
            spent = (54 if accepted else 17) + binding
            need = spent if accepted else 44
            fixture(path, HELPERS + owner, body, cells=cells, frames=3)
            check_summary(cli, path, cells=peak, frames=3)
            lines = invoke(cli, 'trace', path).splitlines()
            receipt(lines, 'call record(', need=need, spent=spent, returned=need - spent,
                    held=0, cells=8 + len(dst), peak=peak)
            check_array(lines, 'drop dst ', dst, len(dst))
            check_array(lines, 'drop src ', readings, 2)
            check_array(lines, 'drop untouched ', [71], 1)
            check_array(lines, 'drop report ', [mark], 1)
            total(lines, work=19 + spent, free=512 - 19 - spent)

        fixture(path, HELPERS, setup + f'''
          call copyReadings(dst, src, {offset}) then word sum {{
            call stamp(report, word sum);
            drop sum;
          }} else {{ call stamp(report, 99); }};
          drop dst; drop src; drop report; drop untouched;
        ''', cells=cells, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        status = 'ok' if accepted else 'full'
        event, ledger = trace_event(lines, f'call copyReadings(dst, src, {offset}) -> {status} ')
        spent = 39 if accepted else 2
        require(fields(event).get('result') == result, event)
        require(fields(event)['reserved'] == 39 and fields(event)['spent'] == spent
                and fields(event)['returned'] == 39 - spent, event)
        require(fields(ledger)['work'] == spent + 1, ledger)
        check_array(lines, 'drop dst ', dst, len(dst))
        check_array(lines, 'drop src ', readings, 2)
        check_array(lines, 'drop untouched ', [71], 1)
        check_array(lines, 'drop report ', [mark], 1)


def check_contract(cli, path):
    body = prepare(ZERO_READINGS) + '''
      let ((dst, src), report) = call retry((dst, src), report, 3);
      drop dst; drop src; drop report;
    '''
    for cells, need, spent, dst, mark, occupancy, peak in (
        (10, 174, 51, [40, *ZERO_READINGS], 0, 9, 10),
        (9, 182, 40, [40], 40, 7, 7),
    ):
        fixture(path, HELPERS + CAPPED, body, cells=cells, frames=4)
        check_summary(cli, path, cells=peak, frames=4)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'call retry(', need=need, spent=spent, returned=need - spent,
                held=0, cells=occupancy, peak=peak)
        check_array(lines, 'drop dst ', dst, len(dst))
        check_array(lines, 'drop src ', ZERO_READINGS, 2)
        check_array(lines, 'drop report ', [mark], 1)
        total(lines, work=15 + spent, free=512 - 15 - spent)

    # The first call spends two body steps on refusal. Preflight must set
    # aside the full four-step refusal cap before funding the retry.
    fixture(path, HELPERS + CAPPED, body, cells=9, frames=4, steps=183)
    reject(cli, path, 'need 172 free steps, only 171 guaranteed')
    fixture(path, HELPERS + CAPPED, body, cells=10, frames=3)
    reject(cli, path, 'dispatch needs 4 frames, capacity 3')


def check_saved_sibling(cli, path):
    declarations = HELPERS + '''
      own fn remember(array, word value) returns (cell, array) { save value; }
      own fn restore(cell, array) returns array { take value; borrow stamp(value); }
      own fn carry((array, array), cell) returns ((array, array), cell) {
        borrow first.copyReadings(0) then word sum {
          borrow first.first.stamp(sum);
        } else {};
      }
    '''
    body = prepare([8, 13]) + '''
      let (saved, report) = call remember(report, 173);
      let ((dst, src), saved) = call carry((dst, src), saved);
      let report = call restore(saved, report);
      drop dst; drop src; drop report;
    '''
    for cells, dst in ((10, [40]), (11, [61, 8, 13])):
        fixture(path, declarations, body, cells=cells, frames=3)
        lines = invoke(cli, 'trace', path).splitlines()
        _, ledger = trace_event(lines, 'call carry(')
        require(fields(ledger)['held'] == 1, ledger)
        check_array(lines, 'drop dst ', dst, len(dst))
        check_array(lines, 'drop src ', [8, 13], 2)
        check_array(lines, 'drop report ', [173], 1)


def check_fixed_visits(cli, path):
    # Fixed visits reserve no cells. A successful empty scan still runs
    # the final helper, whose edit and returned zero must agree.
    declarations = '''
      fn add(mut array dst, word n) steps infer {
        for x in dst { set x = x + n; }
      }
      fn increment(mut array dst) returns word steps infer {
        for x in dst { set x = x + 1; return x; }
        return 1;
      }
      fn apply(mut array dst, array src) returns word steps infer {
        for item in src { call add(dst, item); }
        return call increment(dst);
      }
      own fn run((array, array), array) returns ((array, array), array)
      prove { extra_cells <= 0; progress with 0 free_cells; } {
        borrow first.apply() then word result {
          second { commit(result); match { ok {} short {} } }
        } else {};
      }
    '''
    for src, value, work in (([], 0, 23), ([3], 3, 32)):
        cells = 5 + len(src)
        fixture(path, declarations, f'''
          array a; push a 4294967295;
          array b; {'push b 3;' if src else ''}
          array c; push c 9;
          let ((a, b), c) = call run((a, b), c);
          drop a; drop b; drop c;
        ''', cells=cells, frames=3)
        checked = invoke(cli, 'check', path)
        # Helper body 8, dispatch 1, explicit forwarding return 1.
        require('finish(n) = 10' in checked and 'verified extra_cells <= 0' in checked, checked)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'call run(', need=work, spent=work, returned=0, held=0, cells=cells, peak=cells)
        check_array(lines, 'drop a ', [value], 1)
        check_array(lines, 'drop b ', src, len(src))
        check_array(lines, 'drop c ', [value], 1)

    # A zero emit rate on a preallocated batch does not change its public sum.
    fixture(path, declarations + '''
      own fn plain(array, array) returns loan { borrow apply(); }
    ''')
    invoke(cli, 'check', path)
    fixture(path, declarations + '''
      own fn bad(array, array) returns (array, array) { borrow apply() into value; }
    ''')
    reject(cli, path, "use 'then word'")


def check_fixed_edits(cli, path):
    helper = '''
      fn lookup(mut array dst, array keys, array table, word pos) returns word steps at_most 40 {
        let key = 0;
        let value = 17;
        if index i = pos in keys {
          load keys[i] into key;
          if index j = key in table {
            load table[j] into value;
            if index k = 0 in dst { store dst[k] value; }
          }
        }
        return value;
      }
    '''
    # The tag relation must preserve every separate spare guarantee across
    # the bare edit, including that of the destination whose words change.
    owner = '''
      linear Bundle {
        Packed(array, (array, array));
        measure room = spare first;
        measure keys = spare second.first;
        measure table = spare second.second;
      }
      own fn edit(Bundle) returns (array, (array, array))
      prove {
        grant <= 44, extra_cells <= 0, frames <= 2;
        spare first >= input.room;
        spare second.first >= input.keys;
        spare second.second >= input.table;
        progress with 0 free_cells;
      } {
        match { Packed { borrow lookup(0); } }
      }
      own fn record((array, (array, array)), array, word pos)
          returns ((array, (array, array)), array)
      prove { grant <= 51, extra_cells <= 0, frames <= 2; progress with 0 free_cells; } {
        borrow first.lookup(pos) into value;
        second { commit(value); match { ok {} short {} } }
      }
    '''
    # A hit returns a real zero. Both paths reserve the padded entry grant,
    # reuse the same storage and restore the readers in declaration order.
    for pos, dst, report, spent in ((0, 0, 0, 30), (1, 83, 17, 19)):
        body = f'''
          array dst; push dst 83;
          array keys; push keys 1;
          array table; push table 33; push table 0;
          array report; push report 19;
          let ((dst, (keys, table)), report) = call record((dst, (keys, table)), report, {pos});
          drop dst; drop keys; drop table; drop report;
        '''
        fixture(path, helper + owner, body, steps=59, cells=9, frames=2)
        check_summary(cli, path, cells=9, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'call record(', need=44, spent=spent, returned=44 - spent,
                held=0, cells=9, peak=9)
        check_array(lines, 'drop dst ', [dst], 1)
        check_array(lines, 'drop keys ', [1], 1)
        check_array(lines, 'drop table ', [33, 0], 2)
        check_array(lines, 'drop report ', [report], 1)
        fixture(path, helper + owner, body, steps=58, cells=9, frames=2)
        reject(cli, path, 'need 44 free steps, only 43 guaranteed')

    for before, after, error in (
        ('grant <= 44', 'grant <= 43', 'grant: cannot prove'),
        ('input.table', 'input.keys', 'cannot prove spare'),
        ('borrow lookup(0)', 'borrow second.lookup(0)', "expected '(array, (array, array))'"),
        ('first.lookup(pos)', 'lookup(pos)', "expected '(array, (array, array))'"),
    ):
        fixture(path, helper + owner.replace(before, after))
        reject(cli, path, error)

    # A nested scan quotes the quadratic on the sum of the actual lengths,
    # independently of the number of readers in the right-associated row.
    for count in (1, 3):
        readers = [f'src{i}' for i in range(count)]
        params = ', '.join(f'array {name}' for name in readers)
        port, handles = 'array', readers[-1]
        for name in reversed(['dst'] + readers[:-1]):
            port, handles = f'(array, {port})', f'({name}, {handles})'
        declarations = f'''
          fn copyLast(mut array dst, {params}) steps infer {{
            let x = 0;
            repeat len({readers[-1]}) {{
              if index i = 0 in {readers[-1]} {{
                load {readers[-1]}[i] into x;
                repeat len(dst) {{
                  if index j = 0 in dst {{ store dst[j] x; }}
                  next;
                }}
              }}
              next;
            }}
          }}
          own fn copy{port} returns {port}
          prove {{ grant <= 6*capacity*capacity + 7*capacity + 6, extra_cells <= 0, frames <= 2; }} {{
            borrow copyLast();
          }}
        '''
        body = '\n'.join([
            'array dst; push dst 0;',
            *(f'array {name}; push {name} {i};' for i, name in enumerate(readers, 1)),
            f'let {handles} = call copy{handles};',
            'drop dst;', *(f'drop {name};' for name in readers),
        ])
        n = count + 1
        need = 6 * n * n + 7 * n + 6
        fixture(path, declarations, body, cells=2 * n, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'call copy(', need=need, spent=19, returned=need - 19,
                held=0, cells=2 * n, peak=2 * n)
        check_array(lines, 'drop dst ', [count], 1)
        for i, name in enumerate(readers, 1):
            check_array(lines, f'drop {name} ', [i], 1)


def check_replacement(cli, path):
    # A resource promise alone allows a provider that returns a different
    # word. The consumer still has to account for every possible result.
    reference = LIBRARY / 'sample-capture.vlib'
    original = reference.read_text()
    start = original.index('  let total')
    end = original.index('\n}', start)
    alternate = original[:start] + '  return 1;' + original[end:]
    candidate = path.with_name(reference.name)
    client = reference.with_suffix('.v').read_text()
    summaries = []
    for code, value, spent in ((original, 0, 42), (alternate, 1, 29)):
        candidate.write_text(code)
        invoke(cli, 'check', candidate, '--against', reference, 'captureWithChecksum')
        path.write_text(client)
        summary = owner_summary(invoke(cli, 'check', path), 'captureWithChecksum')
        for cells, grant, work, mark in ((8, 49, 8, 4294967292), (9, 58, spent, value)):
            lines = invoke(cli, 'trace', path, '--cells', str(cells)).splitlines()
            receipt(lines, 'call captureWithChecksum(', need=grant, spent=work, returned=grant - work,
                    held=0, cells=cells - 1, peak=7 if cells == 8 else 9)
            check_array(lines, 'drop checksum ', [mark], 1)
            check_array(lines, 'drop readings ', [4, 99], 2)
            check_array(lines, 'drop log ', [4294967292] + ([4] if cells == 9 else []), cells - 7)
            total(lines, work=17 + work, free=58 - work)

        # Private savings settle too late to pay for the last drop.
        path.write_text(client.replace('draw 75;', 'draw 74;'))
        reject(cli, path, 'need 1 free steps, only 0 guaranteed')

        # A second client branches on the answer. Its common upper bound
        # survives substitution even though the exact entry quotes differ.
        fixture(path, '''
          use "sample-capture.vlib";
          own fn accept(array, array, word limit) returns (array, array) {
            borrow captureBatch(limit) then word checksum {
              if checksum == 0 {
                second { trim 2; match { ok {} short {} } }
              } else {}
            } else {};
          }
        ''', '''
          array log; push log 4294967292;
          array readings; push readings 4; push readings 99;
          let (log, readings) = call accept(log, readings, 2);
          drop log; drop readings;
        ''', cells=7, frames=3)
        summaries.append((summary, owner_summary(invoke(cli, 'check', path), 'accept')))
        lines = invoke(cli, 'trace', path).splitlines()
        need, actual, readings = (57, 41, []) if value == 0 else (51, 22, [4, 99])
        receipt(lines, 'call accept(', need=need, spent=actual, returned=need - actual,
                held=0, cells=6, peak=7)
        check_array(lines, 'drop readings ', readings, 2)
        check_array(lines, 'drop log ', [4294967292, 4], 2)

    require(summaries[0] == summaries[1], summaries)


def check_finish_errors(cli, path):
    extra = '''
      fn skip(mut array dst) steps infer {}
      fn grow(mut array dst) returns word steps infer {
        let next = 1; try reserve dst else return; push dst next; return next;
      }
      fn param(mut array dst, word n) returns word steps infer { return n; }
    '''
    for finish, reason in (
        ('return call checksum(src);', 'is not the borrowed array'),
        ('return call skip(dst);', 'does not return a word'),
        ('return call grow(dst);', 'must preserve length and cannot reserve'),
        ('return call param(dst);', 'cannot require word arguments here'),
        ('call skip(dst);', 'word function requires an explicit result'),
    ):
        fixture(path, extra + HELPERS.replace('return call checksum(dst);', finish))
        reject(cli, path, reason)
    fixture(path, HELPERS + CAPPED.replace('word maxSize) returns word', 'word maxSize)'))
    reject(cli, path, 'contract and implementation have different return types')
    fixture(path, HELPERS.replace('word offset) returns word', 'word offset)'))
    reject(cli, path, "'return call' requires a word result")


def check_diagnostics(cli, path):
    for port, body, error in (
        ('(array, array)', 'borrow copyReadings(offset) then word offset {} else {};',
         "duplicate word 'offset'"),
        ('(array, array)', 'borrow copyReadings(sum) then word sum {} else {};',
         "unknown word 'sum'"),
        ('(array, array)', 'borrow copyReadings(offset) then word sum {} else { borrow first.stamp(sum); };',
         "unknown word 'sum'"),
        ('(array, array)', 'borrow copyReadings(offset) then word sum {} else {}; borrow first.stamp(sum);',
         "unknown word 'sum'"),
        ('(array, array)', 'borrow copyReadings(offset) into sum;', "use 'then word'"),
        ('array', 'borrow copyReadings(offset) then word sum {} else {};',
         "expected '(array, array)', found 'array'"),
        ('(array, array)', 'borrow first.second.copyReadings(offset) then word sum {} else {};',
         'require a pair of owners'),
        ('(array, array)', 'borrow copyReadings() then word sum {} else {};',
         'expects 1 word arguments, got 0'),
    ):
        fixture(path, HELPERS + f'own fn bad({port}, word offset) returns {port} {{ {body} }}')
        reject(cli, path, error)

    for helper, error in (
        ('''fn badStream(mut array dst, array src) steps infer {
              for reading in src { call appendReading(dst, reading); }
            }''', 'does not return a word'),
        ('''fn badStream(mut array dst, array src) returns word steps infer {
              for reading in src { emit dst reading; }
              return 0;
            }''', 'requires a single preallocation before edits'),
        ('''fn badStream(mut array dst, array src, array other) returns word steps infer {
              for x in src, y in other prefer x <= y as reading { emit dst reading; }
              return 0;
            }''', 'requires one shared input'),
    ):
        fixture(path, HELPERS + helper + '''
          own fn bad(array, array) returns (array, array) {
            borrow badStream() then word sum {} else {};
          }
        ''')
        reject(cli, path, error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / 'stream-completion.v'
        check_nested(cli, path)
        check_contract(cli, path)
        check_saved_sibling(cli, path)
        check_fixed_visits(cli, path)
        check_fixed_edits(cli, path)
        check_replacement(cli, path)
        check_finish_errors(cli, path)
        check_diagnostics(cli, path)
    print('Stream loan completion checks passed.')


if __name__ == '__main__':
    main()
