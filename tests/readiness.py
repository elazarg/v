#!/usr/bin/env -S python3 -B
"""Check a concrete pool continuation after changing a contract provider."""

import argparse
from pathlib import Path
import tempfile

from funding import reject
from selection_baseline import array_words, fields, trace_event
from shortlist import ROOT, invoke, require


def program(side, live, steps):
    # Each provider cancels the same reservation on a different owner.
    # The contract leaves the distribution of spare capacity unspecified.
    return f'''pool steps {steps} cells 9 slots 0 frames 2 {{
  own fn prepare(array, array) returns (array, array)
  prove {{ grant <= capacity + 12, extra_cells <= 2*capacity + 1, frames <= 1; }} {{
    {side} {{ reserve 1; match {{ ready {{ cancel; }} refused {{}} }} }}
  }}

  own fn usePrep(array, array) returns (array, array)
  prove {{ grant <= capacity + 13, extra_cells <= 2*capacity + 1, frames <= 2; }} {{
    call contract prepare();
  }}

  own fn retry(array) returns array {{
    reserve 2;
    match {{ ready {{ fill 8; }} refused {{}} }}
  }}

  draw {steps};
  array a; push a 9;
  array b; push b 2;
  let (a, b) = call usePrep(a, b);
  array scratch;
  {'' if live else 'drop scratch;'}
  let a = call retry(a);
  {'drop scratch;' if live else ''}
  drop a;
  drop b;
}}
'''


def probe(cli, path, side, live):
    path.write_text(program(side, live, 24))
    checked = invoke(cli, 'check', path)
    require('uses contract prepare' in checked and 'verified grant <= capacity + 13' in checked,
            checked)
    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, 'call usePrep(')
    require(fields(event) == dict(need=8, spent=7, returned=1, held=0), event)
    require(fields(ledger)['cells'] == 5, ledger)

    # With three cells free, a replacement of size three fits and four fails.
    refused = live and side == 'first'
    a, _ = trace_event(lines, 'drop a ')
    b, final = trace_event(lines, 'drop b ')
    require(array_words(a) == ([9] if refused else [9, 8, 8]), a)
    capacity = 4 if side == 'first' else 3
    require(fields(a)['capacity'] == (2 if refused else capacity), a)
    require(array_words(b) == [2] and fields(b)['capacity'] == (1 if side == 'first' else 2), b)
    require(fields(final)['cells'] == fields(final)['held'] == 0, final)

    minimum = 21 if refused else 24
    funding = invoke(cli, 'funding', path)
    require(f'minimum-initial={minimum} ' in funding, funding)
    require(fields(lines[-1])['work'] == minimum, lines[-1])
    path.write_text(program(side, live, 21))
    if refused:
        invoke(cli, 'check', path)
        require(fields(invoke(cli, 'trace', path).splitlines()[-1])['free'] == 0, 'unused funding')
    else:
        reject(cli, path, 'need 1 free steps, only 0 guaranteed' if live else 'need 7 free steps, only 6 guaranteed')
    caller = checked[checked.index('own usePrep('):checked.index('own retry(')]
    return caller, event, ledger


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'client.v'
        observations = [probe(cli, path, side, live)
                        for side in ('first', 'second') for live in (False, True)]
        require(all(row == observations[0] for row in observations), observations)
    print('Pool retry checks passed with both preparation providers.')


if __name__ == '__main__':
    main()
