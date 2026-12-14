#!/usr/bin/env -S python3 -B
"""Check product-owner transfers and stereo reservation receipts through the CLI."""

import argparse
from pathlib import Path
import shutil
import tempfile

from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


STEREO = """
  use "duplex.vlib";
  own fn record(StereoAttempt) returns (array, array) {
    match { Ready { call fillStereo(5, 7); } Refused {} }
  }
  own fn discard(StereoAttempt) returns (array, array) {
    match { Ready { call cancelStereo(); } Refused {} }
  }
"""
PAIR = """
  linear Bundle { Both(array, array); }
  own fn pack(array, array) returns Bundle { wrap Bundle.Both; }
  own fn unpack(Bundle) returns (array, array) { match { Both {} } }
  own fn pass(array, array) returns (array, array) { first {} second {} }
"""


def fixture(path, body, *, declarations=STEREO, cells=9, steps=100, frames=2):
    path.write_text(
        f'pool steps {steps} cells {cells} slots 0 frames {frames} {{\n'
        f'{declarations}\n  draw {steps};\n{body}\n}}\n'
    )


def reject(cli, path, expected):
    for command in ('check', 'trace'):
        error = invoke(cli, command, path, accept=False)
        require(expected in error, f'{command} expected {expected!r}, got {error.strip()!r}')


def receipt(lines, prefix, *, need, spent, returned, held, cells, peak):
    call, ledger = trace_event(lines, prefix)
    call_fields, ledger_fields = fields(call), fields(ledger)
    for name, expected in dict(need=need, spent=spent, returned=returned, held=held).items():
        require(call_fields.get(name) == expected, call)
    require(ledger_fields['work'] == spent and ledger_fields['held'] == held, ledger)
    require(ledger_fields['cells'] == cells, ledger)
    require(ledger_fields.get('during', cells) == peak, ledger)


def array_drop(lines, name, words, capacity):
    event, _ = trace_event(lines, f'drop {name} ')
    require(array_words(event) == words and fields(event)['capacity'] == capacity, event)


def stereo_body(close='record', count=2, empty=False):
    push = '' if empty else 'push a 9; push b 2;'
    return f"""
  array a;
  array b;
  {push}
  let attempt = call reserveStereo(a, b, {count});
  let (a, b) = call {close}(attempt);
  drop a;
  drop b;
"""


def check_stereo(cli, path):
    body = stereo_body()

    # Both original arrays occupy four cells. The first growth needs another three.
    # Check that a left refusal short-circuits before the right reservation.
    fixture(path, body, cells=6, frames=1)
    checked = invoke(cli, 'check', path)
    require('peak cells=4 slots=0 frames=1' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call reserveStereo(', need=7, spent=6, returned=1, held=0, cells=4, peak=4)
    array_drop(lines, 'a', [9], 1)
    array_drop(lines, 'b', [2], 1)

    # One cell below the required peak, only the left reservation can fit.
    # Cancellation keeps its new capacity, releases the held credits, and leaves both samples intact.
    fixture(path, body, cells=8, frames=1)
    checked = invoke(cli, 'check', path)
    require('peak cells=7 slots=0 frames=1' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call reserveStereo(', need=14, spent=12, returned=2, held=0, cells=6, peak=7)
    receipt(lines, 'call record(', need=2, spent=2, returned=0, held=0, cells=6, peak=6)
    array_drop(lines, 'a', [9], 3)
    array_drop(lines, 'b', [2], 1)

    # At the exact peak, both acquisitions hold credits until the client fills the block.
    fixture(path, body, cells=9, steps=31)
    checked = invoke(cli, 'check', path)
    require('linear StereoBlock (opaque)' in checked and 'Channels' not in checked, checked)
    require('peak cells=9 slots=0 frames=2' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call reserveStereo(', need=17, spent=11, returned=0, held=6, cells=8, peak=9)
    receipt(lines, 'call record(', need=6, spent=12, returned=0, held=0, cells=8, peak=8)
    array_drop(lines, 'a', [9, 5, 5], 3)
    array_drop(lines, 'b', [2, 7, 7], 3)
    require(lines[-1] == 'total host=0 free=0 work=31 burned=0', lines[-1])

    fixture(path, body, steps=22)
    reject(cli, path, 'need 17 free steps, only 16 guaranteed')
    fixture(path, body, frames=1)
    reject(cli, path, 'dispatch needs 2 frames, capacity 1')

    # The first cancel releases credits before the second, while both owners stay live.
    body = stereo_body(close='discard')
    fixture(path, body, steps=28)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call discard(', need=5, spent=8, returned=3, held=0, cells=8, peak=8)
    array_drop(lines, 'a', [9], 3)
    array_drop(lines, 'b', [2], 3)
    require(lines[-1] == 'total host=0 free=1 work=27 burned=0', lines[-1])
    fixture(path, body, steps=27)
    reject(cli, path, 'need 5 free steps, only 4 guaranteed')

    fixture(path, stereo_body(count=0, empty=True), cells=2, steps=21)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call reserveStereo(', need=11, spent=9, returned=0, held=2, cells=2, peak=2)
    array_drop(lines, 'a', [], 0)
    array_drop(lines, 'b', [], 0)


def check_pair_transfers(cli, path):
    pack = 'array a; array b; let bundle = call pack(a, b);'
    unpack = 'let (a, b) = call unpack(bundle);'
    close = 'drop a; drop b;'
    fixture(path, f'{pack} {unpack} let (a, b) = call pass(a, b); {close}',
            declarations=PAIR, cells=2, steps=11, frames=1)
    checked = invoke(cli, 'check', path)
    require('peak cells=2 slots=0 frames=1' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call pack(', need=2, spent=2, returned=0, held=0, cells=2, peak=2)
    receipt(lines, 'call unpack(', need=2, spent=2, returned=0, held=0, cells=2, peak=2)
    receipt(lines, 'call pass(', need=3, spent=3, returned=0, held=0, cells=2, peak=2)
    require(lines[-1] == 'total host=0 free=0 work=11 burned=0', lines[-1])

    for body, error in (
        ('array a; let bundle = call pack(a, a);', "duplicate input owner 'a'"),
        (f'{pack} push a 1; {unpack} {close}', "no live handle 'a'"),
        (f'{pack} {unpack} let (x, y) = call unpack(bundle);', "no live handle 'bundle'"),
        (f'{pack} let (x, x) = call unpack(bundle);', "duplicate output owner 'x'"),
        (f'{pack} array x; let (a, x) = call unpack(bundle);', "handle 'x' is already live"),
        (f'{pack} drop bundle;', "cannot drop 'bundle'"),
    ):
        fixture(path, body, declarations=PAIR)
        reject(cli, path, error)


def check_private_payload(cli, path):
    for definition in (
        'own fn forge(pending, pending) returns StereoBlock { wrap StereoBlock.Channels; }',
        'own fn open(StereoBlock) returns (pending, pending) { match { Channels {} } }',
        'own fn openFirst(StereoBlock, array) returns ((pending, pending), array) '
        '{ match first { Channels {} } }',
    ):
        fixture(path, '', declarations=STEREO + definition)
        reject(cli, path, "constructors of 'StereoBlock' are private to its defining module")


def check_lights(cli, path):
    # The first strip has three words, the second has one. Zero, one or
    # both positions fit. After the second pulse the short walk is closed.
    for cells in (7, 8, 9):
        for pulses in range(5):
            commands = ['array a; push a 5; push a 80; push a 60;',
                        'array b; push b 30;', 'let bank = call powerOn(a, b);']
            commands.extend('let bank = call pulse(bank, 10);' for _ in range(pulses))
            commands += ['let (a, b) = call powerOff(bank);', 'drop a; drop b;']
            fixture(path, '\n'.join(commands), declarations='use "lights.vlib";',
                    cells=cells, steps=256)
            checked = invoke(cli, 'check', path)
            require(f'peak cells={cells} slots=0 frames=2' in checked, checked)
            lines = invoke(cli, 'trace', path).splitlines()
            active = int(cells >= 8 and pulses <= 3) + int(cells >= 9 and pulses <= 1)
            _, close = trace_event(lines, 'call powerOff(')
            require(fields(close)['cells'] == 7 and fields(close)['held'] == 0, close)
            require(fields(close).get('during', 7) == 7 + active, close)
            front = [max(0, x - 10) if cells >= 8 and i < pulses else x
                     for i, x in enumerate([5, 80, 60])]
            array_drop(lines, 'a', front, 4)
            array_drop(lines, 'b', [20 if cells >= 9 and pulses else 30], 1)


def check_public_bounds(cli, path):
    # Selecting a component does not erase the cost of the eventual public exit.
    for side, inputs in (('first', 'Request, array'), ('second', 'array, Request')):
        declarations = f"""
  exits Request {{ Early(array); Slow(array); }}
  exits Result {{ Sent(array, array); Failed(array, array); }}
  own fn extra(array, array) returns (array, array) {{ first {{}} }}
  own fn route({inputs}) returns Result {{
    match {side} {{
      Early {{ wrap Result.Sent; }}
      Slow {{ call extra(); wrap Result.Failed; }}
    }}
  }}
"""
        fixture(path, '', declarations=declarations)
        checked = invoke(cli, 'check', path)
        require('on Result.Sent grant at_most 3 extra_cells at_most 0 frames 1' in checked and
                'on Result.Failed grant at_most 5 extra_cells at_most 0 frames 2' in checked, checked)

    library = (LIBRARY / 'lights.vlib').read_text()
    fixture(path, '', declarations=library.replace('grant <= 8', 'grant <= 7'))
    reject(cli, path, 'in powerOff: all inputs: grant: cannot prove 8 ≤ 7')


def check_structure(cli, path):
    nested = 'own fn carry(array, (array, array)) returns (array, (array, array)) {}'
    for body, error in (
        ('let x = call pack(a);', 'expected a pair of owner handles'),
        ('if 1 == 0 { let x = call unpack(y); } else {};', 'expected a pair of owner handles'),
        ('let (x, y) = call pack(a, b);', "expected a single handle for 'Bundle'"),
        ('let (x, y) = call unpack((a, b));', "expected a single handle for 'Bundle'"),
        ('array a; array b; let (a, (b, c)) = call carry(a, (b, a));', "duplicate input owner 'a'"),
        ('array a; array b; array c; let (x, (y, x)) = call carry(a, (b, c));',
         "duplicate output owner 'x'"),
    ):
        fixture(path, body, declarations=PAIR + nested)
        reject(cli, path, error)
    for definition, error in (
        ('own fn bad(array) returns array { first {} }', 'require a pair of owners'),
        ('own fn bad(array) returns array { match second { Ready {} } }', 'requires a pair'),
        ('own fn bad(array, array) returns array { match first { ready {} } }', 'expected a sum type'),
        ('own fn bad(reservation, array) returns (array, array) '
         '{ match first { ready { first { cancel; } } } }', "missing match arm 'refused'"),
        ('own fn bad(reservation, array) returns (array, array) '
         '{ match first { ready {} refused {} } }', 'expected'),
    ):
        fixture(path, '', declarations=definition)
        reject(cli, path, error)

    # A product cannot smuggle a private dependency in from a sibling import.
    (path.parent / 'secret.vlib').write_text('linear Secret { Hide(array); }')
    for invalid in ('linear Bundle { Pair(array, Secret); }',
                    'own fn hide(array, Secret) returns (array, Secret) {}'):
        (path.parent / 'other.vlib').write_text(invalid)
        fixture(path, '', declarations='use "secret.vlib"; use "other.vlib";')
        reject(cli, path, "linear type 'Secret' is not visible")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        shutil.copy(LIBRARY / 'duplex.vlib', folder)
        shutil.copy(LIBRARY / 'lights.vlib', folder)
        path = folder / 'test.v'
        check_stereo(cli, path)
        check_pair_transfers(cli, path)
        check_private_payload(cli, path)
        check_public_bounds(cli, path)
        check_structure(cli, path)
        check_lights(cli, path)
    print('Duplex ownership checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
