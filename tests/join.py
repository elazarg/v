#!/usr/bin/env -S python3 -B
"""Compare shared visit suffixes with the corresponding expanded paths."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from bounded import fixture, trace
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


WORD_MAX = (1 << 32) - 1
SAMPLE_DROPS = (LIBRARY / 'sample-drops.vlib').read_text()
EDIT = '''if sample > reference {
            set dropSize = sample - reference;
            store samples[current] dropSize;
            next;
          } else {
            set dropSize = 0;
            store samples[current] dropSize;
            next;
          }'''
EXPANDED_SAMPLE_DROPS = f'''
fn encodeSampleDrops(mut array samples, word baseline) steps infer {{
  let position = 0;
  let sample = 0;
  let reference = 0;
  let dropSize = 0;
  repeat len(samples) {{
    if index current = position in samples {{
      load samples[current] into sample;
      if sample == 0 {{ break; }} else {{
        set position = position + 1;
        if sample == {WORD_MAX} {{ next; }} else {{
          if index following = position in samples {{
            load samples[following] into reference;
            {EDIT}
          }} else {{
            set reference = baseline;
            {EDIT}
          }}
        }}
      }}
    }} else {{ break; }}
  }}
}}
'''

DESCEND = '''
fn combineRightSibling(mut array data) steps infer {
  let amount = 0;
  let sibling = 0;
  descend i in data {
    if index left = 2 * i + 1 {
      load data[i] into amount;
      if amount == 0 { next left; } else {}
      if index right = 2 * i + 2 {
        load data[right] into sibling;
        set amount = amount + sibling;
      } else {}
      store data[i] amount;
      next left;
    } else { break; }
  }
}
'''
EXPANDED_DESCEND = '''
fn combineRightSibling(mut array data) steps infer {
  let amount = 0;
  let sibling = 0;
  descend i in data {
    if index left = 2 * i + 1 {
      load data[i] into amount;
      if amount == 0 { next left; } else {
        if index right = 2 * i + 2 {
          load data[right] into sibling;
          set amount = amount + sibling;
          store data[i] amount;
          next left;
        } else {
          store data[i] amount;
          next left;
        }
      }
    } else { break; }
  }
}
'''

ASCEND = '''
fn adjustAncestors(mut array data) steps infer {
  let amount = 0;
  ascend i in data {
    if index parent = (i - 1) / 2 {
      load data[i] into amount;
      if amount > 10 { set amount = amount - 10; }
      else { set amount = amount + 1; }
      store data[i] amount;
      next parent;
    } else { break; }
  }
}
'''
EXPANDED_ASCEND = '''
fn adjustAncestors(mut array data) steps infer {
  let amount = 0;
  ascend i in data {
    if index parent = (i - 1) / 2 {
      load data[i] into amount;
      if amount > 10 {
        set amount = amount - 10;
        store data[i] amount;
        next parent;
      } else {
        set amount = amount + 1;
        store data[i] amount;
        next parent;
      }
    } else { break; }
  }
}
'''


def compare(cli, path, factored, expanded, call, words, expected, accesses, reserved, spent):
    capacity = fixture(path, expanded, words, f'call {call};')
    expanded_check = invoke(cli, 'check', path)
    expanded_trace = trace(cli, path, accesses)

    fixture(path, factored, words, f'call {call};')
    factored_check = invoke(cli, 'check', path)
    require(factored_check == expanded_check, f'{factored_check}\nExpanded:\n{expanded_check}')
    lines = trace(cli, path, accesses)
    require(lines == expanded_trace, f'{lines}\nExpanded:\n{expanded_trace}')

    event, ledger = trace_event(lines, f'call {call} -> ok ')
    require(fields(event) == dict(reserved=reserved, spent=spent, returned=reserved - spent,
                                  length=len(expected), capacity=capacity), event)
    require(array_words(event) == expected, event)
    require(fields(ledger)['work'] == spent + 1, ledger)


def check_rejections(cli, path):
    missing_decision = "each visit must end in 'next' or 'break'"
    for declarations, error in (
        (SAMPLE_DROPS.replace('store samples[current]', 'store samples[following]'),
         "'following' is not an index checked on this path"),
        (SAMPLE_DROPS.replace('set reference = baseline;', 'load samples[following] into reference;'),
         "'following' is not an index checked on this path"),
        (DESCEND.replace('store data[i] amount;\n      next left;',
                         'store data[i] amount;\n      next right;'),
         "'right' is not a successor checked on this path"),
        (SAMPLE_DROPS.replace('store samples[current] dropSize;\n      next;',
                              'store samples[current] dropSize;'), missing_decision),
        (ASCEND.replace('} else { break; }', '} else {}'), missing_decision),
        (SAMPLE_DROPS.replace('if sample == 0 { break; } else {}',
                              'if sample == 0 { break; } else { next; }'),
         'unreachable statement after both arms leave the visit'),
    ):
        fixture(path, declarations, [], '')
        rejected = invoke(cli, 'check', path, accept=False)
        require(error in rejected, rejected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    example = LIBRARY / 'sample-drops.v'
    actual = invoke(cli, 'trace', example)
    require(actual == example.with_suffix('.out').read_text(), actual)
    rejected = invoke(cli, 'check', example, '--draw', '253', accept=False)
    require('need 235 free steps, only 234 guaranteed' in rejected, rejected)

    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'join.v'
        for words, expected, accesses, reserved, spent in (
            ([], [], [], 10, 10),
            ([9], [6], ['load 0', 'store 0'], 42, 42),
            ([0, 9], [0, 9], ['load 0'], 74, 19),
            ([WORD_MAX], [WORD_MAX], ['load 0'], 42, 27),
            ([20, 6, WORD_MAX, 7, 4, 0, 30], [14, 0, WORD_MAX, 3, 4, 0, 30],
             ['load 0', 'load 1', 'store 0', 'load 1', 'load 2', 'store 1', 'load 2',
              'load 3', 'load 4', 'store 3', 'load 4', 'load 5', 'store 4', 'load 5'], 234, 162),
        ):
            compare(cli, path, SAMPLE_DROPS, EXPANDED_SAMPLE_DROPS, 'encodeSampleDrops(data, 3)',
                    words, expected, accesses, reserved, spent)

        for words, expected, accesses, reserved, spent in (
            ([5, 3, 19, 2], [24, 3, 19, 2],
             ['load 0', 'load 2', 'store 0', 'load 1', 'store 1'], 90, 63),
            ([0, 3, 19, 2], [0, 3, 19, 2], ['load 0', 'load 1', 'store 1'], 90, 48),
        ):
            compare(cli, path, DESCEND, EXPANDED_DESCEND, 'combineRightSibling(data)',
                    words, expected, accesses, reserved, spent)
        compare(cli, path, ASCEND, EXPANDED_ASCEND, 'adjustAncestors(data)',
                [15, 4, 2, 21], [15, 5, 2, 11], ['load 3', 'store 3', 'load 1', 'store 1'], 64, 51)
        check_rejections(cli, path)
    print('Checked visit join checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        raise SystemExit(str(error)) from error
