#!/usr/bin/env -S python3 -B
"""Try a library from a pool and check common CLI routing mistakes."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from textwrap import dedent

from shortlist import ROOT, invoke, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()

    help_text = invoke(cli, 'help')
    for example in ('v check examples/library/ingest.vlib', 'v explore examples/library/ingest.v'):
        require(example in help_text, help_text)

    with TemporaryDirectory() as tmp:
        library = Path(tmp) / 'demo.vlib'
        library.write_text(dedent('''\
            export incWord, incArray, keep;
            fn incWord(word x) returns word steps infer { return x + 1; }
            fn incArray(mut array buf) steps infer { for x in buf { set x = incWord(x); } }
            own fn keep(array) returns array
              prove { progress with 0 free_cells; grant <= 1, extra_cells <= 0, frames <= 1; } {}
            own fn hidden(array) returns array {}
            '''))
        client = library.with_suffix('.v')
        client.write_text(dedent('''\
            fn ticks(n) steps infer { repeat n { inc; } }
            pool steps 20 cells 2 slots 0 frames 1 {
              use "demo.vlib";
              draw 20;
              array values; push values 4; call incArray(values); drop values;
            }
            '''))

        summary = invoke(cli, 'check', library)
        require('own keep(array)' in summary and 'hidden' not in summary, summary)
        trace = invoke(cli, 'trace', client)
        require('drop values length=1 capacity=1 words=[5]' in trace, trace)
        quote = invoke(cli, 'quote', library, 'incArray', 'direct', '1', '1')
        require('incArray reserved=' in quote and quote.endswith('(direct)\n'), quote)
        checked = invoke(cli, 'check', library, '--against', library, 'keep')
        require('verified keep against reference contract' in checked, checked)
        result = invoke(cli, 'run', client, 'ticks', '2', '4', '6')
        require(result == 'register = 6, fuel remaining = 1\n', result)

        for expected, command, args in (
            ('v trace CLIENT.v', 'trace', (library,)),
            ('v trace FILE.v', 'run', (library, 'incWord', '0', '0', '4')),
            ('unknown function: #0.hidden', 'run', (library, '#0.hidden', '0', '0', '4')),
            ('v check FILE', 'price', (library, 'keep', 'direct-all')),
            ('unknown function: missing', 'price', (library, 'missing', 'direct-all')),
            ('v price FILE incWord auto', 'quote', (client, 'incWord', 'direct', '1', '1')),
            ('v check FILE', 'quote', (library, 'keep', 'direct', '1', '1')),
            ('v price FILE NAME auto', 'quote', (library, 'incArray', 'auto', '1', '1')),
            ('--against expects REFERENCE.vlib', 'check', (library, '--against')),
        ):
            diagnostic = invoke(cli, command, *args, accept=False)
            require(expected in diagnostic, diagnostic)

    print('First library and CLI guidance checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
