#!/usr/bin/env -S python3 -B
"""Check that a stream loan returns both owners and settles its reservation."""

import argparse
from pathlib import Path
import shutil
import tempfile

from duplex import array_drop, receipt, reject
from selection_baseline import fields
from shortlist import LIBRARY, ROOT, invoke, require


READINGS = [8, 4294967295, 3, 5]
RELAYED = [40, 10, 1, 5, 7]
# Three pushes followed by two pops leave length one and capacity four.
# All four old slots must overlap the new allocation.
PREPARE = """
  array src;
  push src 8;
  push src 4294967295;
  push src 3;
  push src 5;
  array dst;
  push dst 40;
  push dst 0;
  push dst 0;
  pop dst;
  pop dst;
"""
RELAY = """
  let result = call relaySamples(dst, src, 2);
  let (dst, src) = call collectRelay(result);
  drop dst;
  drop src;
"""
RELAY_WITH_RECORDER = """
  own fn relayWithRecorder((array, array), array, word offset)
      returns ((array, array), array) {
    first { borrow copyReadings(offset); }
    match first {
      ok { first { first { borrow sealPacket(); } } }
      full {}
    }
  }
  fn sealPacket(mut array packet) steps infer {
    for header in packet { set header = 99; return; }
  }
"""


def fixture(path, body, *, steps=100, cells=15, frames=3, library='relay.vlib', declarations=''):
    path.write_text(f'''pool steps {steps} cells {cells} slots 0 frames {frames} {{
  use "{library}";
  {declarations}
  draw {steps};
  {body}
}}
''')


def check_example(cli):
    client = LIBRARY / 'relay.v'
    summary = invoke(cli, 'check', client)
    require('peak cells=12 slots=0 frames=3' in summary, summary)
    lines = invoke(cli, 'trace', client).splitlines()
    calls = [line.split(' | ', 1) for line in lines if line.startswith('call relaySamples(')]
    require(len(calls) == 2, '\n'.join(lines))
    for (event, ledger), spent, refunded, peak in zip(calls, (5, 27), (22, 0), (11, 12)):
        call = fields(event)
        usage = fields(ledger)
        require(call['reads'] == 1 and call['spent'] == spent and call['returned'] == refunded, event)
        require(usage['work'] == spent + 1 and usage['cells'] == 11, ledger)
        require(usage.get('during', usage['cells']) == peak, ledger)
    array_drop(lines, 'outbound', [40, 10, 1, 5], 4)
    array_drop(lines, 'readings', READINGS[:3], 4)


def check_admission(cli, path):
    # Entry occupancy is ten cells. The successful receipt keeps eleven
    # cells and needs four temporary cells for the old destination.
    fixture(path, PREPARE + RELAY, cells=14)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call relaySamples(', need=34, spent=5, returned=29, held=0, cells=10, peak=10)
    array_drop(lines, 'dst', [40], 4)
    array_drop(lines, 'src', READINGS, 4)

    fixture(path, PREPARE + RELAY, steps=61)
    summary = invoke(cli, 'check', path)
    require('peak cells=15 slots=0 frames=3' in summary, summary)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call relaySamples(', need=34, spent=34, returned=0, held=0, cells=11, peak=15)
    array_drop(lines, 'dst', RELAYED, 5)
    array_drop(lines, 'src', READINGS, 4)
    require(lines[-1] == 'total host=0 free=0 work=61 burned=0', lines[-1])

    fixture(path, PREPARE + RELAY, frames=2)
    reject(cli, path, 'dispatch needs 3 frames, capacity 2')


def check_refunds(cli, path):
    source = (LIBRARY / 'relay.vlib').read_text()
    target = 'array src, word offset) steps infer'
    require(source.count(target) == 1, 'expected one copyReadings definition')
    library = 'relay-padded.vlib'
    padded = source.replace(target, 'array src, word offset) steps at_most 8*n + 12')
    path.with_name(library).write_text(padded)

    # Setup spends 23, then the call must reserve all 55 remaining credits.
    # The match and drops succeed only if the unused reservation is refunded.
    for cells, spent, after, peak, words, capacity in (
        (14, 5, 10, 10, [40], 4),
        (15, 34, 11, 15, RELAYED, 5),
    ):
        fixture(path, PREPARE + RELAY, library=library, steps=78, cells=cells)
        invoke(cli, 'check', path)
        lines = invoke(cli, 'trace', path).splitlines()
        receipt(lines, 'call relaySamples(', need=55, spent=spent, returned=55 - spent,
                held=0, cells=after, peak=peak)
        array_drop(lines, 'dst', words, capacity)
        array_drop(lines, 'src', READINGS, 4)
        total = fields(lines[-1])
        require(total['work'] == 27 + spent and total['free'] == 51 - spent, lines[-1])

    fixture(path, PREPARE + RELAY, library=library, steps=77)
    reject(cli, path, 'need 55 free steps, only 54 guaranteed')


def check_sibling(cli, path):
    body = PREPARE + """
  array recorder;
  push recorder 70;
  push recorder 71;
  let ((dst, src), recorder) = call relayWithRecorder((dst, src), recorder, 2);
  drop dst;
  drop src;
  drop recorder;
"""
    fixture(path, body, cells=17, declarations=RELAY_WITH_RECORDER)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call relayWithRecorder(', need=35, spent=7, returned=28, held=0, cells=13, peak=13)
    array_drop(lines, 'dst', [40], 4)
    array_drop(lines, 'src', READINGS, 4)
    array_drop(lines, 'recorder', [70, 71], 2)

    fixture(path, body, cells=18, declarations=RELAY_WITH_RECORDER)
    lines = invoke(cli, 'trace', path).splitlines()
    receipt(lines, 'call relayWithRecorder(', need=44, spent=44, returned=0, held=0, cells=14, peak=18)
    array_drop(lines, 'dst', [99, *RELAYED[1:]], 5)
    array_drop(lines, 'src', READINGS, 4)
    array_drop(lines, 'recorder', [70, 71], 2)


def check_disjoint_owners(cli, path):
    for body, error in (
        ('let result = call relaySamples(dst, dst, 2);', "duplicate input owner 'dst'"),
        ('let result = call relaySamples(dst, src, 2); read src 0;', "no live handle 'src'"),
        ('let result = call relaySamples(dst, src, 2); let (x, x) = call collectRelay(result);',
         "duplicate output owner 'x'"),
    ):
        fixture(path, PREPARE + body)
        reject(cli, path, error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_example(cli)
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        shutil.copy(LIBRARY / 'relay.vlib', folder)
        path = folder / 'test.v'
        check_admission(cli, path)
        check_refunds(cli, path)
        check_sibling(cli, path)
        check_disjoint_owners(cli, path)
    print('Relay ownership checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
