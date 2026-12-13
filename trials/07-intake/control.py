"""Probe linked proof dependence on the existing example, outside the blind score."""

import argparse
import json
from pathlib import Path
import tempfile

from harness import DIRECT, LIBRARY, install, run, verify


def provider(n):
    head, body = DIRECT.split('} {\n', 1)
    return head + '''} {
      word x = %d / 2;
      if x == 0 {
        %s
      } else {
        reorder (reference, samples) to (samples, reference);
        wrap CaptureSpace.Full;
      }
    }
    ''' % (n, body.rstrip()[:-1])


def probe(cli, folder, source):
    (folder / 'example.v').write_text(source)
    try:
        lines = run(cli, folder, 'check', 'example.v')
    except ValueError as error:
        if 'in markMissing:' not in str(error) or 'cannot prove' not in str(error):
            raise
        return str(error)
    return next(line for line in lines if line.startswith('own markMissing('))


def control(cli, folder):
    verify('protocol.sha256')
    source = (LIBRARY / 'variable-retry.v').read_text().replace('variable-retry.vlib', 'space.vlib')
    tightened = source.replace('2*width + 20', '2*width + 19')
    guarded = source.replace('Full {}', '''Full {
      if width == 0 {
        first { reserve 1000; match { ready { cancel; } refused {} } }
      } else {}
    }''')
    results = {}
    for name in ('direct', 'tickets'):
        install(folder, name)
        results[name] = dict(original=probe(cli, folder, source), tighter=probe(cli, folder, tightened))

    summaries, traces, unchecked = [], [], []
    for n in (0, 1):
        (folder / 'space.vlib').write_text(provider(n))
        (folder / 'example.v').write_text(source)
        summaries.append(run(cli, folder, 'check', 'example.v'))
        traces.append(run(cli, folder, 'trace', 'example.v'))
        results[f'{n}/2'] = probe(cli, folder, guarded)
        # Remove only the caller assertion to compare execution when it fails.
        prefix, separator, suffix = guarded.partition('prove {')
        if not separator:
            raise ValueError('missing grant in example')
        (folder / 'example.v').write_text(prefix + suffix.split('}', 1)[1])
        unchecked.append(run(cli, folder, 'trace', 'example.v'))
    results['same_summary'] = summaries[0] == summaries[1]
    results['same_trace'] = traces[0] == traces[1]
    results['same_guarded_trace_without_clause'] = unchecked[0] == unchecked[1]
    return results


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(control(parser.parse_args().cli.resolve(), Path(tmp)), indent=2, sort_keys=True))
