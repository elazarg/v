#!/usr/bin/env -S python3 -B
"""Exercise named capped visits in both heap selection and telemetry batches."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from selection_baseline import array_words, fields
from shortlist import LIBRARY, MODES, ROOT, invoke, require


def replace(source, old, new):
    require(source.count(old) == 1, f'expected one occurrence of {old!r}')
    return source.replace(old, new)


def factor(source, stream, dst, item, limit, below, full, extra=''):
    below_arm = f'if len({dst}) < {limit} {{ call {below}({dst}, {item}); }}'
    full_arm = f'else {{ call {full}({dst}, {item}{extra}); }}'
    branch = f'{below_arm}\n    {full_arm}'
    weight = ', word weight' if extra else ''
    binding = f'fn {stream}('
    visitor = (f'fn offer(mut array {dst}, word {limit}, word {item}{weight}) steps infer {{\n'
               f'  {below_arm}\n  {full_arm}\n}}\n\n')
    visit = f'call offer({dst}, {limit}, {item}{extra});'
    implementation = replace(replace(source, branch, visit), binding, visitor + binding)
    contract = (f'\ncontract fn published(mut array {dst}, array values, word {limit}{weight}) '
                f'steps at_most 200*n*n + 400*n + 50 '
                f'frames 5 append capped {limit} on full steps at_most 3 = {stream};\n')
    return implementation + contract, visit


def check_batch(cli, client, library, name, extra, expected):
    source = f'''pool steps 50000 cells 9 slots 0 frames 5 {{
  use "{library.name}";
  draw 50000;
  array readings;
  push readings 20;
  push readings 30;
  push readings 5;
  array dst;
  push dst 10;
  array scratch;
  call {name}(dst, readings, 2{extra}) else {{
    read dst 0;
    drop scratch;
    call {name}(dst, readings, 2{extra});
  }};
  drop dst;
  drop readings;
}}
'''
    client.write_text(source)
    trace = invoke(cli, 'trace', client).splitlines()
    first, retry = [line for line in trace if line.startswith(f'call {name}(')]
    require(' -> full ' in first and fields(first)['spent'] == 3, first)
    require(array_words(first) == [10] and fields(first)['capacity'] == 1, first)
    require(any(line.startswith('read dst 0 -> 10 ') for line in trace), '\n'.join(trace))
    require(' -> ok ' in retry and array_words(retry) == expected, retry)
    require(fields(retry)['capacity'] == 2 and fields(retry)['during'] == 9, retry)
    kept, = [line for line in trace if line.startswith('drop readings ')]
    require(array_words(kept) == [20, 30, 5], kept)

    # The retry now has one less cell than the new block requires.
    client.write_text(replace(source, 'cells 9', 'cells 8'))
    invoke(cli, 'trace', client, accept=False)


def check_standalone(cli, client, library, extra, expected):
    client.write_text(f'''pool steps 1000 cells 2 slots 0 frames 5 {{
  use "{library.name}";
  draw 1000;
  array dst;
  call offer(dst, 1, 10{extra});
  call offer(dst, 1, 5{extra});
  drop dst;
}}
''')
    trace = invoke(cli, 'trace', client).splitlines()
    below, full = [line for line in trace if line.startswith('call offer(')]
    for event, word in ((below, 10), (full, expected)):
        require(' -> ok ' in event and array_words(event) == [word], event)
        require(fields(event)['capacity'] == 1 and fields(event)['cells'] == 2, event)


def check_quotes(cli, library, stream, extras):
    for mode in MODES:
        zero = invoke(cli, 'quote', library, stream, mode, '1', '1', '3', '--words', '0', *extras)
        require(fields(zero)['reserved'] == 2, zero)
        quote = invoke(cli, 'quote', library, 'published', mode, '1', '1', '3', '--words', '0', *extras)
        require(fields(quote) == {'reserved': 4850, 'ceiling': 4850, 'frames': 5}, quote)


def check_invalid(cli, folder, source, visit, dst, item, limit, below, full, extra):
    variants = {
        'growing-full-branch': replace(source, f'else {{ call {full}({dst}, {item}{extra}); }}',
                                       f'else {{ call {below}({dst}, {item}); }}'),
        'premature-edit': replace(source, f'    {visit}', f'    call {full}({dst}, 1{extra}); {visit}'),
        'premature-return': source.replace(f'if {limit} == 0', f'if {limit} == 1'),
        'missing-argument': replace(source, visit, f'call offer({dst}, {limit}{extra});'),
        'varying-limit': replace(source, visit, f'call offer({dst}, {item}, {limit}{extra});'),
    }
    for name, text in variants.items():
        invalid = folder / (name + '.vlib')
        invalid.write_text(text)
        invoke(cli, 'check', invalid, accept=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()

    cases = (
        ('heap.vlib', ('nsmallest', 'dst', 'x', 'k', 'append_max', 'replace_max'), '', [5, 10], 5),
        ('telemetry.vlib', ('record_samples', 'log', 'sample', 'limit', 'append_sample',
                            'count_overflow'), ', weight', [80, 20], 20),
    )
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        shutil.copyfile(LIBRARY / 'descent.vlib', folder / 'descent.vlib')
        client = folder / 'client.v'
        for name, spec, extra, expected, standalone in cases:
            library = folder / name
            source, visit = factor((LIBRARY / name).read_text(), *spec, extra)
            library.write_text(source)
            stream, *branch = spec
            check_quotes(cli, library, stream, ('2',) if extra else ())
            for target in (stream, 'published'):
                check_batch(cli, client, library, target, ', 2' if extra else '', expected)
            check_standalone(cli, client, library, ', 2' if extra else '', standalone)
            check_invalid(cli, folder, source, visit, *branch, extra)

    # A padded standalone visitor still provides its growth policy.
    # Direct calls reserve 1 + 1 + 2 + (20*d + 24) per visit at d = 1, 2, 3.
    scores = LIBRARY / 'scores.v'
    for mode, grant, frames in [('direct', 208, 4), ('inline', 154, 1)]:
        quote = invoke(cli, 'quote', scores, 'import_scores', mode, '1', '1', '3', '--words', '3')
        require(fields(quote)['reserved'] == grant and fields(quote)['frames'] == frames, quote)
    print('Named capped visit checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
