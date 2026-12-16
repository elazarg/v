#!/usr/bin/env -S python3 -B
"""Run the V snippets that introduce the library language."""

from pathlib import Path
import re
import shutil
import sys
import tempfile
from textwrap import indent

from shortlist import LIBRARY, ROOT, invoke, require


def snippets(relative):
    return re.findall(r'^```v\n(.*?)^```$', (ROOT / relative).read_text(), re.M | re.S)


def excerpt(relative, start):
    matches = [code for code in snippets(relative) if code.startswith(start)]
    require(len(matches) == 1, f'expected one {start!r} example in {relative}')
    return matches[0]


def check_timer(cli, folder):
    guarded = excerpt('docs/Verification.md', 'fn remaining(')
    reference = folder / 'timer.vlib'
    candidate = folder / 'unguarded.vlib'
    reference.write_text(guarded)
    candidate.write_text(guarded.replace('if t == 0 { return 0; }', ''))
    # A cheaper grant still permits modular underflow.
    invoke(cli, 'check', candidate, '--against', reference, 'remaining')
    client = folder / 'timer.v'
    for provider in (reference, candidate):
        for t in (0, 1, 2**32 - 1):
            client.write_text(f"""pool steps 20 cells 1 slots 0 frames 0 {{
              use "{provider.name}";
              draw 20;
              word answer = remaining({t});
              drop answer;
            }}""")
            output = invoke(cli, 'trace', client)
            expected = max(0, t - 1) if provider == reference else (t - 1) % 2**32
            require(f'drop answer value={expected} ' in output, output)


def check(cli, folder):
    check_timer(cli, folder)
    version = (ROOT / 'lean-toolchain').read_text().strip().split(':v')[-1]
    for guide in ('README.md', 'docs/Guide.md'):
        require(f'Lean {version}' in (ROOT / guide).read_text(),
                f'{guide} should name the pinned Lean {version}')
    encoder = excerpt('README.md', 'fn encode(')
    demo = excerpt('README.md', 'pool steps ')
    booking = excerpt('README.md', 'use "booking.vlib";')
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

    # The README adapter includes its imports and public surface. Check
    # the shorter excerpt in the reference against that same source.
    guide = 'docs/Language.md'
    surface = excerpt(guide, 'use "booking.vlib";')
    scalar, = [s for s in snippets(guide) if 'fn double(' in s]
    guarded, = [s for s in snippets(guide) if 'fn increment(' in s]
    comparator = excerpt(guide, 'fn compareExchange(')
    visit = excerpt(guide, 'if index shelf')
    walk = excerpt(guide, 'fn reachesRoot(')
    amortized = excerpt(guide, 'repeat len(samples)')
    helper = excerpt(guide, 'fn appendSample(')
    # Keep the excerpts in sync with the executable examples.
    require(comparator in (LIBRARY / 'network.vlib').read_text(), comparator)
    require(indent(visit, '    ') in (LIBRARY / 'shipping.v').read_text(), visit)
    source.write_text(scalar)
    trace = invoke(cli, 'trace', source)
    require('drop result value=42' in trace and 'total host=0 free=0 work=9' in trace, trace)
    source.write_text(guarded)
    trace = invoke(cli, 'trace', source)
    require('drop sample value=0' in trace and 'total host=0 free=2 work=6' in trace, trace)
    source.write_text(guarded.replace('draw 8;', 'draw 7;'))
    require('drop sample' in invoke(cli, 'check', source, accept=False), guarded)
    require(booking.startswith(surface), surface)
    submit = excerpt('examples/README.md', 'own fn submitReading(')
    for name, body in (('booking', booking), ('ingest', 'use "ingest.vlib";\n' + submit)):
        shutil.copy(LIBRARY / f'{name}.vlib', folder)
        adapter = folder / 'adapter.vlib'
        adapter.write_text(body)
        checked = invoke(cli, 'check', adapter)
        require('uses contract' in checked and 'progress from linked' not in checked, checked)

    source.write_text("pool steps 500 cells 7 slots 0 frames 1 {\n" + walk + """
  draw 500;
  array links;
  push links 1; push links 0; push links 2;
  call reachesRoot(links, 0);
  call reachesRoot(links, 2);
  call reachesRoot(links, 3);
  drop links;
}""")
    trace = invoke(cli, 'trace', source)
    require(re.findall(r'result=(\d+)', trace) == ['0', '1', '0'], trace)

    source.write_text("""pool steps 500 cells 13 slots 0 frames 1 {
  fn sumThirds(mut array samples, word pos) returns word steps infer {
    let item = 0;
    let sum = 0;
""" + amortized + """
    return sum;
  }
  draw 500;
  array samples;
  push samples 1; push samples 2; push samples 3;
  push samples 4; push samples 5; push samples 6;
  call sumThirds(samples, 0);
  call sumThirds(samples, 1);
  call sumThirds(samples, 4294967295);
  drop samples;
}""")
    trace = invoke(cli, 'trace', source)
    require(re.findall(r'result=(\d+)', trace) == ['9', '4', '0'], trace)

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
