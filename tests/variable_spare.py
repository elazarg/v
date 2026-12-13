#!/usr/bin/env -S python3 -B
"""Check variable spare guarantees across ownership calls and provider swaps."""

import argparse
from pathlib import Path
import shutil
import tempfile

from loan import check_array, check_summary, fixture, reject
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


PROVIDER = 'variable-retry.vlib'
IMPORT = f'use "{PROVIDER}";'
EXAMPLE = LIBRARY / 'variable-retry.v'

DIRECT = """
exits CaptureSpace { Ready(array, array); Full(array, array); }

own fn prepareCapture(array, array, word width) returns CaptureSpace
prove {
  grant <= capacity + width + 14, extra_cells <= 2*capacity + width, frames <= 2;
  on Ready spare first >= width;
} {
  second { reserve width; }
  match second {
    ready {
      second { cancel; }
      reorder (reference, samples) to (samples, reference);
      wrap CaptureSpace.Ready;
    }
    refused {
      reorder (reference, samples) to (samples, reference);
      wrap CaptureSpace.Full;
    }
  }
}
"""

SINGLE = """
  exits BufferSpace { Ready(array); Full(array); }
  own fn prepareBuffer(array, word width) returns BufferSpace
  prove { on Ready spare >= width; } {
    reserve width;
    match {
      ready { cancel; wrap BufferSpace.Ready; }
      refused { wrap BufferSpace.Full; }
    }
  }
"""


def check_capture(cli, path, frames, *, grant=20):
    checked = check_summary(cli, path, cells=9, frames=frames)
    require('on CaptureSpace.Ready verified spare first >= width' in checked, checked)
    require(f'verified grant <= capacity + 2*width + {grant}, extra_cells <= 2*capacity + width'
            in checked, checked)
    trace = invoke(cli, 'trace', path)
    lines = trace.splitlines()
    for args, cells in (('255, 0', 5), ('255, 3', 8), ('254, 1', 8)):
        _, ledger = trace_event(lines, f'call markMissing((reference, samples), {args}) ')
        state = fields(ledger)
        require(state['cells'] == cells and state['held'] == 0, ledger)
        if args == '255, 3':
            require(state['during'] == 9, ledger)
        else:
            require('during' not in state, ledger)
    check_array(lines, 'drop samples ', [41, 255, 255, 255], 4)
    check_array(lines, 'drop reference ', [19], 1)
    return trace


def check_pool_boundaries(cli, path, source, frames):
    # Isolate one call so the previous or next request cannot alter the result.
    declarations = source[source.index(IMPORT):source.index('draw 128;')]
    for width in (1, 2, 3, 4, 5, 7, 8, 13, 16, 23):
        body = f"""
          array reference; push reference 19;
          array samples; push samples 41;
          word width = {width};
          let (samples, reference) = call markMissing(reference, samples, 255, word width);
          drop width; drop samples; drop reference;
        """
        # Five live cells coexist with a replacement of size 1 + width.
        peak = 5 + 1 + width
        for cells in (peak - 1, peak):
            fixture(path, declarations, body, cells=cells, frames=frames)
            lines = invoke(cli, 'trace', path).splitlines()
            _, ledger = trace_event(lines, 'call markMissing(')
            state = fields(ledger)
            written = width if cells == peak else 0
            require(state['held'] == 0 and state['cells'] == 5 + written, ledger)
            require(state.get('during') == (peak if written else None), ledger)
            check_array(lines, 'drop samples ', [41] + [255] * written, 1 + written)
            check_array(lines, 'drop reference ', [19], 1)


def check_literal_and_reorder(cli, path, source, frames):
    # The refused arm exceeds the cap unless the caller proves a same-width retry fits.
    fallback = 'refused { reserve 1000; match { ready { cancel; } refused {} } }'
    client = source.replace('refused {}', fallback)
    path.write_text(client)
    check_capture(cli, path, frames)

    retry = 'first { reserve width; match { ready { fill marker; } refused {} } }'
    reordered = f"""
        reorder (samples, reference) to (reference, samples);
        second {{ reserve width; match {{ ready {{ fill marker; }} {fallback} }} }}
        reorder (reference, samples) to (samples, reference);
    """
    require(retry in source, 'missing retry in capture example')
    reordered_client = source.replace('2*width + 20', '2*width + 22').replace(retry, reordered)
    path.write_text(reordered_client)
    check_capture(cli, path, frames, grant=22)
    path.write_text(reordered_client.replace('second { reserve', 'first { reserve'))
    reject(cli, path, 'cannot prove')

    literal = f"""
      {IMPORT}
      own fn markThree(array, array, word marker) returns (array, array)
      prove {{ grant <= capacity + 30, extra_cells <= 2*capacity + 3; }} {{
        call prepareCapture(3);
        match {{
          Ready {{ first {{ reserve 3; match {{ ready {{ fill marker; }} {fallback} }} }} }}
          Full {{}}
        }}
      }}
    """
    body = """
      array reference; push reference 19;
      array samples; push samples 41;
      let (samples, reference) = call markThree(reference, samples, 255);
      drop samples; drop reference;
    """
    fixture(path, literal, body, cells=8)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop samples ', [41, 255, 255, 255], 4)
    check_array(lines, 'drop reference ', [19], 1)
    fixture(path, literal.replace('reserve 3;', 'reserve 4;'))
    reject(cli, path, 'cannot prove')


def check_public_boundary(cli, path, provider, source):
    # The provider still retains width slots internally, but publishes zero.
    provider.write_text(DIRECT.replace('spare first >= width', 'spare first >= 0'))
    fixture(path, IMPORT)
    require('verified spare first >= 0' in invoke(cli, 'check', path), DIRECT)
    path.write_text(source)
    reject(cli, path, 'cannot prove')

    fixture(path, IMPORT)
    for variant in (
        DIRECT.replace('spare first >= width', 'spare second >= width'),
        DIRECT.replace('word width) returns', 'word width, word unrelated) returns')
        .replace('spare first >= width', 'spare first >= unrelated'),
        DIRECT.replace('reserve width;', 'reserve 0;'),
    ):
        provider.write_text(variant)
        reject(cli, path, 'cannot prove spare')

    fixture(path, """
      linear HiddenBuffer { Saved(array); }
      own fn hide(array, word width) returns HiddenBuffer
      prove { on Saved spare >= width; } { wrap HiddenBuffer.Saved; }
    """)
    reject(cli, path, 'not a public exit')

    fixture(path, """
      own fn claimEveryExit(array, word width) returns array
      prove { spare >= width; } {
        reserve width;
        match { ready { cancel; } refused {} }
      }
    """)
    reject(cli, path, 'cannot prove spare')


def check_local_ceiling(cli, path):
    fixture(path, SINGLE)
    require('on BufferSpace.Ready verified spare >= width' in invoke(cli, 'check', path), SINGLE)

    for expr in ('width', 'min(width, width)', 'min(4294967295, width)'):
        fixture(path, SINGLE.replace(
            'reserve width;', f'word alias = {expr}; reserve alias;'))
        require('verified spare >= width' in invoke(cli, 'check', path), expr)

    fixture(path, SINGLE.replace(
        'reserve width;', 'word limited = min(width, len(self)); reserve limited;'))
    reject(cli, path, 'cannot prove spare')

    fixture(path, SINGLE + """
      exits WithReference { Ready(array, array); Full(array, array); }
      own fn prepareAtMost(array, array, word width) returns WithReference
      prove { on Ready spare first >= width; } {
        first {
          word limited = min(width, len(self));
          call prepareBuffer(limited);
        }
        match first {
          Ready { wrap WithReference.Ready; }
          Full { wrap WithReference.Full; }
        }
      }
    """)
    reject(cli, path, 'cannot prove spare')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    source = EXAMPLE.read_text()
    primary = (LIBRARY / PROVIDER).read_text()
    trace = check_capture(cli, EXAMPLE, 3)
    require(trace == EXAMPLE.with_suffix('.out').read_text(), 'variable-retry trace changed')
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / EXAMPLE.name
        provider = path.with_name(PROVIDER)
        shutil.copyfile(LIBRARY / 'tickets.vlib', path.with_name('tickets.vlib'))
        for implementation, frames in ((primary, 3), (DIRECT, 2)):
            provider.write_text(implementation)
            check_pool_boundaries(cli, path, source, frames)
            check_literal_and_reorder(cli, path, source, frames)
        check_public_boundary(cli, path, provider, source)
        check_local_ceiling(cli, path)
    print('Variable spare-capacity checks passed.')


if __name__ == '__main__':
    main()
