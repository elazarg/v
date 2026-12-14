#!/usr/bin/env -S python3 -B
"""Run the V snippets that introduce the library language."""

from pathlib import Path
import re
import shutil
import sys
import tempfile

from shortlist import LIBRARY, ROOT, invoke, require


def snippets(relative):
    return re.findall(r'^```v\n(.*?)^```$', (ROOT / relative).read_text(), re.M | re.S)


def check(cli, folder):
    encoder, demo, booking = snippets('README.md')
    library = folder / 'examples/library'
    library.mkdir(parents=True)
    codec = library / 'codec.vlib'
    codec.write_text(encoder)
    source = folder / 'demo.v'
    source.write_text(demo)
    trace = invoke(cli, 'trace', source)
    require('words=[3, 4]' in trace and 'total host=0 free=0 work=27' in trace, trace)
    codec.write_text(encoder.replace('steps infer', 'steps at_most 9*n'))
    error = invoke(cli, 'check', codec, accept=False)
    require('at n=0, estimate 1 exceeds limit 0' in error, error)

    # These excerpts define client functions. Supply only their documented imports.
    submit, = snippets('examples/README.md')
    for name, body in (('booking', booking), ('ingest', submit)):
        shutil.copy(LIBRARY / f'{name}.vlib', folder)
        adapter = folder / 'adapter.vlib'
        adapter.write_text(f'use "{name}.vlib";\n' + body)
        checked = invoke(cli, 'check', adapter)
        require('uses contract' in checked and 'progress from linked' not in checked, checked)

    helper, = snippets('docs/Language.md')
    lib = folder / 'append.vlib'
    lib.write_text(helper)
    source.write_text("""pool steps 64 cells 2 slots 0 frames 3 {
  use "append.vlib";
  own fn attempt(array) returns array {
    call contract trySample(11);
    match { ok {} full {} }
  }
  draw 64;
  array log;
  array scratch;
  let log = call attempt(log);
  drop scratch;
  let log = call attempt(log);
  drop log;
}""")
    trace = invoke(cli, 'trace', source)
    require('drop log length=1 capacity=1 words=[11]' in trace, trace)
    lib.write_text(helper.replace('capacity + 5', 'capacity + 4'))
    require('in trySample:' in invoke(cli, 'check', source, accept=False), helper)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v', Path(folder))
    print('Library reference and walkthrough examples checked.')
