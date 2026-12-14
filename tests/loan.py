#!/usr/bin/env -S python3 -B
"""Check borrowed array calls and their prices inside ownership functions."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


RADIX = 2 ** 32
LEFT = (RADIX - 2, 1, 8, 29)
RIGHT = (9, 4, 15, 2)
LEFT_BASE = RADIX - 1
RIGHT_BASE = 6

PADDED_HELPER = """
  own fn touch(array, word amount) returns array {
    borrow inspect(amount, 0);
    borrow inspect(4, 2);
  }
  fn edit(mut array buf, word amount, word offset) returns word steps infer {
    for sample in buf {
      set sample = sample + amount - offset;
      return sample;
    }
    return amount;
  }
  fn inspect(mut array buf, word amount, word offset) returns word steps at_most 2*n + 20 {
    return call edit(buf, amount, offset);
  }
"""


def fixture(path, declarations, body='', *, steps=512, cells=12, frames=3):
    path.write_text(
        f'pool steps {steps} cells {cells} slots 0 frames {frames} {{\n'
        f'{declarations}\n  draw {steps};\n{body}\n}}\n'
    )


def reject(cli, path, expected):
    for command in ('check', 'trace'):
        error = invoke(cli, command, path, accept=False)
        require(expected in error, f'{command} expected {expected!r}, got {error.strip()!r}')


def check_summary(cli, path, cells, frames):
    checked = invoke(cli, 'check', path)
    require(f'peak cells={cells} slots=0 frames={frames}' in checked, checked)
    return checked


def receipt(lines, name, *, need, spent, returned, cells, reads=0):
    event, ledger = trace_event(lines, f'call {name}(')
    detail, state = fields(event), fields(ledger)
    require(detail == dict(need=need, spent=spent, returned=returned, held=0,
                           **({'reads': reads} if reads else {})), event)
    require(state['work'] == spent + reads and state['held'] == 0, ledger)
    require(state['cells'] == cells and state.get('during', cells) == cells, ledger)


def check_array(lines, prefix, words, capacity):
    event, _ = trace_event(lines, prefix)
    require(array_words(event) == list(words), event)
    require(fields(event)['capacity'] == capacity, event)


def total(lines, *, free, work):
    require(lines[-1] == f'total host=0 free={free} work={work} burned=0', lines[-1])


def deltas(samples, previous):
    result = []
    for sample in samples:
        result.append((sample - previous) % RADIX)
        previous = sample
    return result


def channel(name, samples, length):
    return [f'  array {name};',
            *(f'  push {name} {sample};' for sample in samples),
            *([f'  pop {name};'] * (len(samples) - length))]


def check_example(cli):
    path = LIBRARY / 'stereo-codec.v'
    checked = check_summary(cli, path, cells=9, frames=2)
    require('linear StereoPacket (opaque)' in checked and 'Deltas' not in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'encodeStereo', need=55, spent=55, returned=0, cells=9, reads=1)
    receipt(lines, 'openStereo', need=2, spent=2, returned=0, cells=9)
    check_array(lines, 'read left ', deltas(LEFT[:3], LEFT_BASE), 4)
    check_array(lines, 'read right ', deltas(RIGHT[:2], RIGHT_BASE), 2)
    receipt(lines, 'decodeStereo', need=44, spent=44, returned=0, cells=9, reads=1)
    check_array(lines, 'drop left ', LEFT[:3], 4)
    check_array(lines, 'drop right ', RIGHT[:2], 2)
    trace_event(lines, f'drop leftBase value={LEFT_BASE} ')
    total(lines, free=0, work=126)


def check_product_lengths(cli, path):
    for left, right in ((0, 0), (0, 3), (3, 0), (1, 2), (4, 3)):
        steps = 64 + 9 * (left + right)
        body = '\n'.join([
            *channel('a', LEFT, left), *channel('b', RIGHT, right),
            f'  let packet = call encodeStereo(a, b, {LEFT_BASE}, {RIGHT_BASE});',
            '  let (a, b) = call openStereo(packet);',
            '  drop a; drop b;',
        ])
        fixture(path, 'use "stereo-codec.vlib";', body, steps=steps, frames=2)
        check_summary(cli, path, cells=12, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        price = 10 + 9 * (left + right)
        receipt(lines, 'encodeStereo', need=price, spent=price, returned=0, cells=10)
        check_array(lines, 'drop a ', deltas(LEFT[:left], LEFT_BASE), 4)
        check_array(lines, 'drop b ', deltas(RIGHT[:right], RIGHT_BASE), 4)


def check_refunds(cli, path):
    for length in (0, 2, 4):
        samples = (RADIX - 1, 17, 31, 23)
        body = '\n'.join([
            *channel('a', samples, length),
            '  array spareLeft; array spareRight;',
            '  let a = call touch(a, 5);',
            '  drop a; drop spareLeft; drop spareRight;',
        ])
        setup = 17 - length
        # The helper visits at most one sample. Its forwarding return adds four steps.
        work = 14 if length else 7
        grant = 2 * length + 20
        # One outer dispatch and two inner dispatches with two operands apiece.
        # Only the second reservation includes the first helper's already-spent work.
        need, spent, returned = 7 + work + grant, 7 + 2 * work, grant - work
        steps = setup + need
        fixture(path, PADDED_HELPER, body, steps=steps, cells=7)
        check_summary(cli, path, cells=7, frames=3)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'touch', need=need, spent=spent, returned=returned, cells=7)
        expected = [6, *samples[1:length]] if length else []
        check_array(lines, 'drop a ', expected, 4)
        total(lines, free=returned - 3, work=setup + spent + 3)

        fixture(path, PADDED_HELPER, body, steps=steps - 1, cells=7)
        reject(cli, path, f'need {need} free steps, only {need - 1} guaranteed')
        fixture(path, PADDED_HELPER, body, steps=steps, cells=7, frames=2)
        reject(cli, path, 'dispatch needs 3 frames, capacity 2')


def check_pair_price(cli, path):
    head = '''use "codec.vlib";
      own fn process(array, array) returns (array, array)
      prove { grant <= 9*capacity + 9, extra_cells <= 0, frames <= 2; }'''
    first = 'first { borrow encode(0); }'
    second = 'second { borrow decode(0); }'
    body = '''array a; array b;
      push a 4; push a 10; push b 2; push b 8;
      let (a, b) = call process(a, b);
      drop a; drop b;'''
    for blocks in ((first, second), (second, first)):
        declaration = head + ' { ' + ' '.join(blocks) + ' }'
        fixture(path, declaration, body)
        summary = invoke(cli, 'check', path)
        require('grant at_most 9*capacity + 9' in summary, summary)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'process', need=41, spent=41, returned=0, cells=6)
        check_array(lines, 'drop a ', (4, 6), 2)
        check_array(lines, 'drop b ', (2, 10), 2)
        fixture(path, declaration.replace('9*capacity', '8*capacity'))
        reject(cli, path, 'grant: cannot prove')
    # Two passes over the same component cannot share the capacity coefficient.
    fixture(path, head + ' { ' + first + second.replace('second', 'first') + ' }')
    reject(cli, path, 'grant: cannot prove')


def check_price_forms(cli, path):
    for cost, upper in (
        ('2*bits(n) + 3', '2*capacity + 7'),
        ('0*(n*n*n) + 3', '5'),
        ('n*n + 3', 'capacity*capacity + 5'),
        ('(n+2)*(n+5)', 'capacity*capacity + 7*capacity + 12'),
        ('n*bits(n+2) + 1', 'capacity*capacity + 3*capacity + 3'),
        ('n*n*n + 3', None),
    ):
        fixture(path, f'''own fn wrapped(array) returns array {{ borrow cheap(); }}
            fn cheap(mut array buf) steps at_most {cost} {{}}''')
        if upper is None:
            reject(cli, path, 'exceeds degree two')
        else:
            checked = invoke(cli, 'check', path)
            require(f'grant at_most {upper} extra_cells' in checked, checked)


def check_log_policy(cli, path):
    for library in ('log-policy.vlib', 'telemetry.vlib'):
        shutil.copy(LIBRARY / library, path.parent)
    source = (LIBRARY / 'log-policy.v').read_text()
    for cells, need, spent, words in (
        (7, 57, 16, [10]), (8, 57, 16, [10]),
        (9, 57, 51, [80, 20]), (10, 57, 51, [80, 20]),
        (11, 50, 28, [10, 20, 30, 40]),
    ):
        path.write_text(source.replace('cells 9', f'cells {cells}'))
        lines = invoke(cli, 'trace', path).splitlines()
        event, _ = trace_event(lines, 'call recordBlock(')
        require(fields(event) == dict(need=need, spent=spent, returned=need - spent, held=0), event)
        check_array(lines, 'drop log ', words, len(words))
        check_array(lines, 'drop samples ', [20, 30, 40], 4)
        total(lines, free=70 - 17 - spent, work=17 + spent)
    path.write_text(source.replace('70', '69'))
    reject(cli, path, 'need 57 free steps, only 56 guaranteed')
    library = path.with_name('log-policy.vlib')
    library.write_text(library.read_text().replace('capacity + 16', 'capacity + 15'))
    path.write_text(source)
    reject(cli, path, 'grant: cannot prove')


def check_rejections(cli, path):
    # Eighteen setup steps leave the exact grant, but reading leftBase costs one more.
    path.write_text((LIBRARY / 'stereo-codec.v').read_text().replace('126', '73'))
    reject(cli, path, 'need 56 free steps, only 55 guaranteed')
    for definition, error in (
        ('own fn bad(array) returns array { borrow ghost(); }',
         "unknown array function 'ghost'"),
        ('own fn bad(array) returns array { borrow encode(); }',
         "'encode' expects 1 word arguments, got 0"),
        ('own fn bad(array) returns array { borrow encode(0, 1); }',
         "'encode' expects 1 word arguments, got 2"),
        ('own fn bad(array) returns array { borrow encode(4294967296); }',
         'exceeds 4294967295'),
        ('own fn bad(array) returns array { borrow encode(seed); }',
         "unknown word 'seed'"),
        ('own fn bad(StereoPacket) returns StereoPacket { borrow encode(0); }',
         "expected 'array', found 'StereoPacket'"),
        ('own fn bad(pending) returns pending { borrow encode(0); }',
         "expected 'array', found 'pending'"),
        ('own fn bad(array, array) returns (array, array) { borrow encode(0); }',
         "expected 'array', found '(array, array)'"),
        ('own fn bad(array, array) returns loan { wrap loan.ok; }',
         'use borrow to construct a loan'),
        ('own fn bad(array) returns loan { borrow streaming(); }\n'
         'fn streaming(mut array a, array b) steps infer { for x in b { emit a x; } }',
         "expected '(array, array)', found 'array'"),
        ('own fn bad(array, array) returns loan { borrow streaming(); }\n'
         'fn streaming(mut array a, array b) steps infer { for x in b { emit a x; } }',
         'requires a single preallocation before edits'),
        ('own fn bad(array, array) returns loan { borrow streaming(); }\n'
         'fn streaming(mut array a, array b, array c) steps infer { for x in b { emit a x; } }',
         'requires one shared input'),
        ('own fn bad(array) returns array { borrow growing(1); }\n'
         'fn growing(mut array a, word value) steps infer { try reserve a else return; push a value; }',
         'borrow requires a fixed-length array helper'),
        # A zero reservation always succeeds, but both arms must type-check.
        ('own fn bad(array) returns array { reserve 0; '
         'match { ready { cancel; } refused { borrow encode(); } } }',
         "'encode' expects 1 word arguments, got 0"),
    ):
        fixture(path, 'use "stereo-codec.vlib";\n' + definition)
        reject(cli, path, error)

    for body, error in (
        ('array a; let a = call touch(a, word missing); drop a;',
         "no live handle 'missing'"),
        ('array a; array seed; let a = call touch(a, word seed); drop a; drop seed;',
         "'seed' is not a word"),
        ('array a; word seed = 7; drop seed; let a = call touch(a, word seed); drop a;',
         "no live handle 'seed'"),
    ):
        fixture(path, PADDED_HELPER, body)
        reject(cli, path, error)


def check_commit(cli, path):
    declarations = """
      own fn pack(array, (array, array)) returns commit { borrow scan(); }
      own fn unpack(commit) returns (array, (array, array)) { match { ok {} short {} } }
      fn scan(mut array report, array a, array b) steps at_most 100*n + 99 {
        let sum = 0;
        for x in a, y in b prefer x <= y as item { set sum = sum + item; }
        commit report(sum);
      }
    """
    body = """
      array a; array b; array report;
      let result = call pack(report, (a, b));
      let (report, (a, b)) = call unpack(result);
      drop a; drop b; drop report;
    """
    # A padded declaration still requires the entire grant on an empty report.
    fixture(path, declarations, body, cells=3, steps=104, frames=2)
    checked = check_summary(cli, path, cells=3, frames=2)
    short = next(line for line in checked.splitlines() if line.startswith('  on commit.short'))
    require('grant at_most 100*capacity + 101' in short and 'net_debit at_most 4' in short, short)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'pack', need=101, spent=4, returned=97, cells=3)
    total(lines, free=92, work=12)
    fixture(path, declarations, body, steps=103)
    reject(cli, path, 'need 101 free steps, only 100 guaranteed')
    for args, name in (('report, (report, b)', 'report'), ('report, (a, a)', 'a')):
        fixture(path, declarations, body.replace('pack(report, (a, b))', f'pack({args})'))
        reject(cli, path, f"duplicate input owner '{name}'")
    guarded = declarations.replace('borrow scan();', 'borrow scan(1);').replace(
        'array b) steps', 'array b, word stop) steps').replace('for x in', 'if stop == 0 { return; } for x in')
    for invalid, message in (
        (declarations.replace('borrow scan();', 'wrap commit.ok;'), 'use borrow to construct a commit'),
        (declarations.replace('pack(array, (array, array))', 'pack(array, array)'),
         "expected '(array, (array, array))', found '(array, array)'"),
        (declarations.replace('short {}', ''), "missing match arm 'short'"),
        (guarded, 'unguarded two-reader cursor ending in commit'),
    ):
        fixture(path, invalid)
        reject(cli, path, message)


def check_visibility(cli, path):
    wrapper = path.with_name('wrapper.vlib')
    wrapper.write_text('own fn leaked(array) returns array { reserve 0;\n'
                       'match { ready { cancel; } refused { borrow hidden(); } } }\n')
    helper = 'fn hidden(mut array buf) steps infer {}\n'
    path.with_name('hidden.vlib').write_text(helper)
    for declarations in ('use "wrapper.vlib";\n' + helper,
                         'use "hidden.vlib"; use "wrapper.vlib";'):
        fixture(path, declarations)
        reject(cli, path, "array function 'hidden' is not visible in this library")

    wrapper.write_text('use "hidden.vlib";\n' + wrapper.read_text())
    fixture(path, 'use "wrapper.vlib";')
    invoke(cli, 'check', path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_example(cli)
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        shutil.copy(LIBRARY / 'codec.vlib', folder)
        shutil.copy(LIBRARY / 'stereo-codec.vlib', folder)
        path = folder / 'loan.v'
        check_product_lengths(cli, path)
        check_refunds(cli, path)
        check_pair_price(cli, path)
        check_price_forms(cli, path)
        check_log_policy(cli, path)
        check_rejections(cli, path)
        check_commit(cli, path)
        check_visibility(cli, path)
    print('Owned array loan checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
