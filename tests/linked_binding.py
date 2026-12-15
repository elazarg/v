#!/usr/bin/env -S python3 -B
"""Run the two source settlement proofs through the parser and file linker."""

import os
from pathlib import Path
import shutil
import sys
import tempfile

from explore import rejected
from shortlist import ROOT, invoke, require


def client(source, name, continuation, steps, cells, body):
    source.write_text(f"""pool steps {steps} cells {cells} slots 0 frames 2 {{
      use "{name}.vlib";
      own fn submit(array, word sample) returns array {{
        save sample; call contract {name}(); {continuation}
      }}
      draw {steps};
      {body}
    }}""")


def prefixed(cli, source, name, continuation, cells, grant, space, copies):
    # A sibling remains live. Installation uses a fresh destination.
    for expr, value, reads in [('0', 0, 0), ('4294967295', 4294967295, 0),
                               ('4294967295 + 1', 0, 3)]:
        client(source, name, continuation, 60, cells, f"""
          array a; push a 17;
          array other; push other 55;
          let result = call submit(a, {expr});
          drop result; drop other;""")
        out = invoke(cli, 'explore', source)
        require(f'sufficient grant={grant + reads} free_cells={space} frames=2' in out, out)
        require('pool_held=0' in out and 'drop other length=1 capacity=1 words=[55]' in out, out)
        words = [17] + [value] * copies
        require(f'drop result length={len(words)} capacity={len(words)} words={words}' in out, out)


EMPTY = 'array a; let a = call submit(a, 7); drop a;'


def linked_binding(cli, folder):
    source = folder / 'submit.v'
    provider = folder / 'stage.vlib'
    reference = folder / 'direct.vlib'
    for body, work in [('', 5), ('save 0; take unused;', 8)]:
        client(source, 'stage', 'take saved;', 10, 3, EMPTY)
        provider.write_text("""own fn stage(cell, array) returns (cell, array)
          prove { grant <= 4, extra_cells <= 1, frames <= 1;
                  progress with 1 free_cells; } { """ + body + ' }')
        if body:
            invoke(cli, 'check', provider, '--against', reference, 'stage')
            rejected(cli, 'check', source, '--cells', '2', contains='save requires one free cell')
            rejected(cli, 'check', source, '--draw', '9', contains='drop a')
        else:
            shutil.copy(provider, reference)
            invoke(cli, 'check', source, '--cells', '2', '--draw', '7')
        out = invoke(cli, 'explore', source)
        require(f'call submit need={work} spent={work} returned=0 pool_held=0' in out, out)
        require('sufficient grant=8 free_cells=2 frames=2' in out, out)
        prefixed(cli, source, 'stage', 'take saved;', 6, grant=8, space=2, copies=0)


def linked_exit(cli, folder):
    source = folder / 'submit.v'
    provider = folder / 'prepare.vlib'
    reference = folder / 'narrow.vlib'
    arms = 'match { ready { fill sample; } refused {} }'
    for width, work, result in [(1, 9, [7]), (2, 8, [])]:
        client(source, 'prepare', arms, 16, 2, EMPTY)
        provider.write_text("""own fn prepare(cell, array) returns reservation
          prove { grant <= capacity + 8, extra_cells <= 2*capacity + 2, frames <= 1;
                  progress with 0 free_cells; }
          """ + f'{{ take unused; reserve {width}; }}')
        if width == 1:
            shutil.copy(provider, reference)
        else:
            invoke(cli, 'check', provider, '--against', reference, 'prepare')
        out = invoke(cli, 'explore', source)
        require(f'call submit need=9 spent={work} returned={9 - work} pool_held=0' in out, out)
        require('sufficient grant=14 free_cells=1 frames=2' in out, out)
        require(f'drop a length={len(result)} capacity={len(result)} words={result}' in out, out)
        rejected(cli, 'check', source, '--frames', '1', contains='dispatch needs 2 frames')
        # Four occupied cells. Growth needs the whole new block while the old one lives.
        for cells in (5, 6, 7):
            copies = width if cells >= 5 + width else 0
            prefixed(cli, source, 'prepare', arms, cells, grant=15, space=1, copies=copies)
        rejected(cli, 'check', source, '--cells', '4', contains='save requires one free cell')
    provider.write_text(provider.read_text().replace('capacity + 8', 'capacity + 9'))
    rejected(cli, 'check', provider, '--against', reference, 'prepare', contains='different grant')


if __name__ == '__main__':
    os.environ.pop('V_DIAGNOSTICS', None)
    cli = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v'
    with tempfile.TemporaryDirectory() as temp:
        linked_binding(cli, Path(temp))
        linked_exit(cli, Path(temp))
    print('Linked settlement and public exit checks passed.')
