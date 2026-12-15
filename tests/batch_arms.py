#!/usr/bin/env -S python3 -B
"""Check call order, storage and pricing in preallocated length branches."""

from pathlib import Path
import sys
import tempfile

from loan import check_array, fixture, reject
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, MODES, ROOT, invoke, require


HELPERS = '''
  fn append(mut array dst, word sample) steps infer {
    try reserve dst else return;
    push dst sample;
  }
  fn add(mut array dst, word amount) steps infer {
    for x in dst { set x = x + amount; }
  }
  fn double(mut array dst) steps infer {
    for x in dst { set x = x * 2; }
  }
'''
ADD = 'call add(dst, item);'
GROW = 'call append(dst, item + offset);'
DOUBLE = 'call double(dst);'
BODY = '''
  array dst; push dst 10;
  array src; push src 2; push src 3;
  call collect(dst, src, 2) else {};
  drop src; drop dst;
'''


def collect(below, full):
    return HELPERS + f'''
      fn collect(mut array dst, array src, word limit) steps infer {{
        let offset = 1;
        for item in src {{
          if len(dst) < limit {{ {below} }} else {{ {full} }}
        }}
      }}
    '''


def check_capture(cli, path):
    original = (LIBRARY / 'sample-capture.vlib').read_text()
    append = 'call appendCapturedSample(log, sample);'
    edited = original.replace(append, 'call skipCapturedSample(log); ' + append)
    path.write_text(edited)
    error = invoke(cli, 'check', path, accept=False)
    require('in captureBatch: cannot prove 13*n + 9 ≤ 12*n + 9' in error, error)
    path.write_text(edited.replace('12*n + 9', '13*n + 9')
                    .replace('12*capacity + 22', '13*capacity + 22'))
    checked = invoke(cli, 'check', path)
    require('preallocate once on full unchanged steps at_most 2' in checked, checked)
    # The new empty helper costs one dispatch per visit in the direct
    # ceiling. Inlining eliminates its entire cost.
    for mode in MODES:
        quote = invoke(cli, 'quote', path, 'captureSamples', mode, '1', '1', '2', '--words', '2')
        reserved, frames = (29, 1) if mode.startswith('inline') else (34, 2)
        require(fields(quote)['reserved'] == reserved and fields(quote)['frames'] == frames, quote)


def check_order(cli, path):
    # Below the limit, add 2 to the original 10, append 3 and double
    # both words. At the limit, double again before adding 3.
    source = collect(ADD + GROW + DOUBLE, DOUBLE + ADD)
    for cells, status, spent, dst in ((7, 'ok', 60, [51, 15]), (6, 'full', 4, [10])):
        fixture(path, source, BODY, cells=cells, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        event, _ = trace_event(lines, f'call collect(dst, src, 2) -> {status} ')
        # Setup 4, copy 1, visits at lengths 1 and 2. The scan after
        # append is priced at n+1, giving a common visit bound of 10*n+18.
        require(fields(event)['reserved'] == 71 and fields(event)['spent'] == spent
                and fields(event)['returned'] == 71 - spent, event)
        check_array(lines, 'drop src ', [2, 3], 2)
        check_array(lines, 'drop dst ', dst, len(dst))

    # A fixed sequence and an empty arm need no extra capacity.
    fixture(path, collect(ADD + DOUBLE, ''), BODY, cells=6, frames=2)
    checked = invoke(cli, 'check', path)
    require('append at_most 0 reserve' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop dst ', [54], 1)


def check_invalid(cli, path):
    for below, full, reason in (
        (GROW + ADD + GROW, DOUBLE, 'at most one growing helper'),
        (GROW, DOUBLE + GROW + ADD, 'full branch must preserve length'),
        (GROW, ADD + 'call double(src);', 'is not the borrowed array'),
        (DOUBLE + 'call append(dst);', ADD, 'expects 1 word arguments'),
        (ADD + 'set offset = item;', DOUBLE, 'only void helper calls'),
    ):
        fixture(path, collect(below, full))
        reject(cli, path, reason)


if __name__ == '__main__':
    cli = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v'
    with tempfile.TemporaryDirectory() as folder:
        check_capture(cli, Path(folder) / 'capture.vlib')
        path = Path(folder) / 'collect.v'
        check_order(cli, path)
        check_invalid(cli, path)
    print('Batch length branch checks passed.')
