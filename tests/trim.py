#!/usr/bin/env -S python3 -B
"""Check owned array trimming and reuse of the retained allocation."""

import argparse
from pathlib import Path
import tempfile

from loan import channel, check_array, check_summary, fixture, receipt, reject, total
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


PROVIDER = 'rollback.vlib'
IMPORT = f'use "{PROVIDER}";'
EXAMPLE = LIBRARY / 'rollback.v'
WORD_MAX = (1 << 32) - 1
SIDES = ('', ' from back', ' from front')
FRONT = ' from front'
SAMPLES = (11, WORD_MAX, 0, 45)
TRIM = """
  own fn trimLog(array, word width) returns array
  prove { grant <= width + 4, extra_cells <= 0, frames <= 1; } {
    trim width;
    match { ok {} short {} }
  }
"""


def trim_declaration(side):
    declaration = TRIM.replace('trim width;', f'trim width{side};')
    if side == FRONT:
        declaration = declaration.replace('width + 4', '2*capacity + 4')
    return declaration


def call_price(side, length, width):
    if width == 0 or width > length:
        return 4
    kept = length - width
    return 4 + width + (2 * kept if side == FRONT else 0)


def check_example(cli):
    checked = check_summary(cli, EXAMPLE, cells=7, frames=2)
    require('on Rollback.Removed verified spare >= width' in checked, checked)
    require('verified grant <= 2*width + 10, extra_cells <= 0, frames <= 2' in checked, checked)
    trace = invoke(cli, 'trace', EXAMPLE)
    require(trace == EXAMPLE.with_suffix('.out').read_text(), 'rollback trace changed')
    lines = trace.splitlines()
    check_array(lines, 'drop log ', [11, 23, 255, 255], 4)
    check_array(lines, 'drop ballast ', [], 0)


def check_trim(cli, path, side):
    declaration = trim_declaration(side)
    for initialized, lengths, ballast, cells in (
        ((), (0,), (), 1), (SAMPLES, range(len(SAMPLES) + 1), ('a', 'b'), 7),
    ):
        capacity = len(initialized)
        for length in lengths:
            # Fill the pool, including when the log has an uninitialized suffix.
            setup = channel('log', initialized, length) + [f'array {name};' for name in ballast]
            drops = ['drop log;', *(f'drop {name};' for name in ballast)]
            for width in (*range(length + 2), WORD_MAX):
                body = '\n'.join([*setup, f'let log = call trimLog(log, {width});', *drops])
                fixture(path, declaration, body, cells=cells, frames=1)
                lines = invoke(cli, 'trace', path).splitlines()
                removed = width if width <= length else 0
                expected = (initialized[removed:length] if side == FRONT
                            else initialized[:length - removed])
                price = call_price(side, length, width)
                receipt(lines, 'trimLog', need=price, spent=price, returned=0, cells=cells)
                check_array(lines, 'drop log ', expected, capacity)


def check_limits(cli, path, side):
    declaration = trim_declaration(side)
    setup = '\n'.join(channel('log', SAMPLES, len(SAMPLES)))
    setup_price = 11
    # Give the call its exact grant and draw the final drop credit afterward.
    for width in (0, 1, len(SAMPLES) + 1):
        price = call_price(side, len(SAMPLES), width)
        grant = setup_price + price
        body = f'{setup}\nlet log = call trimLog(log, {width}); draw 1; drop log;'
        source = (f'pool steps {grant + 1} cells 7 slots 0 frames 1 '
                  f'{{ {declaration} draw {grant}; {body} }}')
        path.write_text(source)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'trimLog', need=price, spent=price, returned=0, cells=5)
        total(lines, free=0, work=grant + 1)

        # The match costs one step. A two-step deficit reaches trim's own gate.
        for deficit in (1, 2):
            path.write_text(source.replace(f'draw {grant};', f'draw {grant - deficit};'))
            reject(cli, path, f'need {price - deficit + 1} free steps, '
                              f'only {price - deficit} guaranteed')


def check_rejections(cli, path):
    fixture(path, TRIM.replace('width + 4', 'width + 3'))
    reject(cli, path, 'grant: cannot prove')
    for side, found in (('sideways', "'sideways'"), ('', "';'")):
        fixture(path, TRIM.replace('trim width;', f'trim width from {side};'))
        reject(cli, path, f"expected 'front' or 'back', found {found}")


def check_literals(cli, path):
    declaration = """
      exits Result { Removed(array); Short(array); }
      own fn discardPair(array) returns Result
      prove { grant <= 10, extra_cells <= 0; on Removed spare >= 2; } {
        trim 1;
        match {
          ok { trim 1; match { ok { wrap Result.Removed; } short { wrap Result.Short; } } }
          short { wrap Result.Short; }
        }
      }
      own fn revise(array) returns array
      prove { extra_cells <= 0; } {
        call discardPair();
        match { Removed { reserve 2; match { ready { fill 7; } refused {} } } Short {} }
      }
    """
    body = 'array log; push log 11; push log 23; let log = call revise(log); drop log;'
    front = declaration.replace('trim 1;', 'trim 1 from front;')
    for variant in (declaration, front.replace('grant <= 10', 'grant <= 4*capacity + 8')):
        fixture(path, variant, body, cells=4, frames=2)
        check_array(invoke(cli, 'trace', path).splitlines(), 'drop log ', [7, 7], 2)


def check_public_spare(cli, path):
    provider = path.with_name(PROVIDER)
    original = provider.read_text()
    client = EXAMPLE.read_text()

    aliased = original.replace('trim width;', 'word count = width; trim count;')
    provider.write_text(aliased.replace('width + 5', 'width + 7'))
    path.write_text(client.replace('2*width + 10', '2*width + 12'))
    check_summary(cli, path, cells=7, frames=2)

    client = client.replace('grant <= 2*width + 10, ', '')
    for side in SIDES:
        declaration = original.replace('trim width;', f'trim width{side};')
        if side == FRONT:
            declaration = declaration.replace('width + 5', '2*capacity + 5')
        provider.write_text(declaration)
        path.write_text(client)
        checked = check_summary(cli, path, cells=7, frames=2)
        require('on Rollback.Removed verified spare >= width' in checked, checked)
        expected = [42, 45, 255, 255] if side == FRONT else [11, 23, 255, 255]
        lines = invoke(cli, 'trace', path).splitlines()
        check_array(lines, 'drop log ', expected, 4)
        for width, spent in ((0, 10), (5, 7)):
            event, _ = trace_event(lines, f'call replaceRejected(log, {width},')
            require(fields(event)['spent'] == spent, event)

        provider.write_text(declaration.replace('spare >= width', 'spare >= 0'))
        reject(cli, path, 'extra_cells: cannot prove')

        fixture(path, IMPORT)
        for claim in ('on Short spare >= width', 'on Removed spare >= 4294967295'):
            provider.write_text(declaration.replace('on Removed spare >= width', claim))
            reject(cli, path, 'cannot prove spare')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_example(cli)
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'trim.v'
        path.with_name(PROVIDER).write_text((LIBRARY / PROVIDER).read_text())
        for side in SIDES:
            check_trim(cli, path, side)
            check_limits(cli, path, side)
        check_rejections(cli, path)
        check_literals(cli, path)
        check_public_spare(cli, path)
    print('Owned trim checks passed.')


if __name__ == '__main__':
    main()
