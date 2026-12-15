#!/usr/bin/env -S python3 -B
"""Exercise the walkthrough as a CLI user, including rejected experiments."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from shortlist import LIBRARY, ROOT, invoke, require


def rejected(cli, *args, contains):
    message = invoke(cli, *args, accept=False)
    require(contains in message, message)
    return message


def indexed(cli, *args):
    # trace-index intentionally writes access events to stderr.
    run = subprocess.run([cli, 'trace-index', *args], check=True,
                         capture_output=True, timeout=20)
    return run.stdout, run.stderr


def compare_runs(cli, folder):
    source = LIBRARY / 'ingest.v'
    original = source.read_text()
    shutil.copy(LIBRARY / 'ingest.vlib', folder)
    copy = folder / 'copy.v'
    report = invoke(cli, 'explore', source, '--cells', '8,9,11')
    expected = []
    for cells, work, pending, log in (
        (8, 46, '[42]', '[11, 23]'),
        (9, 55, '[]', '[11, 23, 31]'),
        (11, 46, '[]', '[11, 23, 31]'),
    ):
        # Replacing an input in memory should match an ordinary source edit.
        copy.write_text(original.replace('cells 9', f'cells {cells}'))
        for cmd in ('check', 'funding', 'trace'):
            overridden = invoke(cli, cmd, source, '--cells', str(cells))
            require(overridden == invoke(cli, cmd, copy), f'{cmd} disagrees with edited source')
        require(indexed(cli, source, '--cells', str(cells)) == indexed(cli, copy), 'index traces differ')
        block = invoke(cli, 'explore', source, '--cells', str(cells))
        require(block.startswith(f'cells={cells}  work={work} '), block)
        require(f'drop pending length={int(cells == 8)} capacity=1 words={pending}' in block, block)
        require(block.rstrip().endswith(f'words={log}'), block)
        expected.append(block)
    require(report == ''.join(expected) and source.read_text() == original, report)
    require('call submitReading need=12 spent=9 returned=3' in report, report)

    # Delay cleanup until after retry. This is cheaper and fails to deliver.
    retry = '    let (log, pending) = call submitReading(log, pending, 31);'
    drop = '    drop decode;'
    copy.write_text(original.replace(f'{drop}\n{retry}', f'{retry}\n{drop}'))
    late = invoke(cli, 'explore', copy)
    require('work=46' in late and late.count('call submitReading need=12 spent=9') == 2, late)
    require('words=[42]' in late and 'words=[11, 23]' in late, late)

    receipt = invoke(cli, 'explore', LIBRARY / 'telemetry.v')
    require('call record_samples full need=47 spent=4 returned=43' in receipt, receipt)

    # A failed preflight must not hide the successful configuration that follows.
    mixed = subprocess.run([cli, 'explore', source, '--draw', '54,55', '--cells', '9'],
                           capture_output=True, text=True, timeout=20)
    require(mixed.returncode == 1 and '1 of 2' in mixed.stderr, mixed)
    require('draw=54 cells=9  rejected' in mixed.stdout and
            'draw=55 cells=9  work=55' in mixed.stdout, mixed.stdout)
    require(mixed.stdout.count('drop pending') == 1, mixed.stdout)
    for cmd in ('check', 'funding', 'trace'):
        error = rejected(cli, cmd, source, '--draw', '54', contains='at line 29: call relayReading')
        require('need 13 free steps, only 12 guaranteed' in error, error)
    short = subprocess.run([cli, 'check', source, '--draw', '54'], capture_output=True,
                           text=True, timeout=20, env={**os.environ, 'V_DIAGNOSTICS': 'short'})
    require(short.returncode == 1 and short.stderr == error.splitlines()[0] + '\n', short)
    summary = invoke(cli, 'check', source, '--steps', '60', '--draw', '55', '--slots', '0')
    require('host=5 free>=0' in summary, summary)
    rejected(cli, 'check', source, '--steps', '55', contains='cannot draw 128')
    rejected(cli, 'check', source, '--frames', '2', contains='at line 22: call submitReading')


def owning_allowances(cli, folder):
    report = 'sufficient grant=29 free_cells=14 frames=2'
    # A common sufficient grant covers different linked receipts. At 29
    # credits the buffered call succeeds but the last drop cannot run.
    path = folder / 'client.v'
    for suffix, need in [('', 18), ('-buffered', 22)]:
        shutil.copy(LIBRARY / f'sample-log{suffix}.vlib', folder / 'provider.vlib')
        path.write_text((LIBRARY / 'sample-log-pair.v').read_text().replace(
            'sample-log-buffered.vlib', 'provider.vlib'))
        actual = invoke(cli, 'explore', path, '--cells', '20', '--draw', str(8 + need))
        require(f'call submitSamples need={need} spent={need} returned=0 pool_held=0' in actual
                and report in actual, actual)
        rejected(cli, 'check', path, '--cells', '20', '--draw', str(7 + need),
                 contains='drop scratch')

    # Argument reads are part of both figures. The first owner keeps two
    # credits across the second call, which sees only its own empty array.
    path.write_text("""pool steps 100 cells 8 slots 0 frames 1 {
      own fn startSlot(array, word n) returns reservation { reserve n; }
      own fn finishSlot(reservation) returns array { match { ready { cancel; } refused {} } }
      draw 100; array a; array b;
      let held = call startSlot(a, word 0 + 1);
      let other = call startSlot(b, 1);
      let b = call finishSlot(other);
      let a = call finishSlot(held);
      drop a; drop b;
    }""")
    lines = invoke(cli, 'explore', path).splitlines()
    require('need=7' in lines[1] and 'pool_held=2' in lines[1] and 'grant=7 ' in lines[2], lines)
    require('need=4' in lines[3] and 'pool_held=4' in lines[3] and 'grant=4 ' in lines[4], lines)
    require('pool_held=2' in lines[5] and 'pool_held=0' in lines[7], lines)


def linked_binding(cli, folder):
    # Textual counterpart to V.Pool.LinkedBinding.settled. The proof starts
    # at syntax trees, while this test also exercises imports and parsing.
    source = folder / 'submit.v'
    source.write_text("""pool steps 10 cells 3 slots 0 frames 2 {
      use "stage.vlib";
      own fn submit(array, word sample) returns array {
        save sample; call contract stage(); take saved;
      }
      draw 10; array a;
      let a = call submit(a, 7);
      drop a;
    }""")
    provider = folder / 'stage.vlib'
    reference = folder / 'direct.vlib'
    for body, work in [('', 5), ('save 0; take unused;', 8)]:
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


def diagnostics(cli, folder):
    client = folder / 'client.v'
    client.write_text((LIBRARY / 'ingest.v').read_text())
    lib = folder / 'ingest.vlib'
    lib.write_text(lib.read_text().replace('capacity + 14', 'capacity + 7'))
    message = rejected(cli, 'check', client, contains=f'at {lib.resolve()}:15')
    require('in tryReading:' in message and 'capacity + 8' in message, message)
    lib.write_text(lib.read_text().replace('capacity + 7', 'capacity + 8'))
    repaired = invoke(cli, 'check', client)
    require('verified grant <= capacity + 8' in repaired, repaired)
    codec = LIBRARY / 'codec.vlib'
    lib.write_text(codec.read_text().replace('steps infer', 'steps at_most 9*n', 1))
    rejected(cli, 'check', client, contains=f'at {lib.resolve()}:3')
    client.write_text(codec.read_text())
    rejected(cli, 'check', client, contains='save them in a .vlib file')
    rejected(cli, 'run', codec, 'encode', '2', '8', '19', contains='inside a pool')
    rejected(cli, 'run', LIBRARY / 'ingest.v', 'submitReading', '0', '0', '0', contains='v trace')

    branch = """pool steps 5 cells 0 slots 0 frames 0 {
  draw 5;
  if 1 == 0 {
    burn 1;
  } else {
    if 2 == 2 {
      burn 5;
    } else {};
  };
}"""
    client.write_text(branch)
    rejected(cli, 'trace', client, contains='at line 7: burn 5')
    client.write_text(branch.replace('burn 1;', 'call missing(data);'))
    rejected(cli, 'check', client, contains='at line 4: call missing')
    client.write_text(branch.replace('burn 1;', 'spawn job missing(0, 0);'))
    rejected(cli, 'check', client, contains='at line 4: spawn job missing')


def options(cli, folder):
    source = LIBRARY / 'ingest.v'
    require('explore examples/library/ingest.v' in invoke(cli, '--help'), 'missing example')
    rejected(cli, 'explore', LIBRARY / 'codec.vlib', contains='requires a pool client')
    rejected(cli, 'trace', source, '--draw', '54,55', contains='use \'v explore\'')
    rejected(cli, 'check', ROOT / 'examples' / 'nested.v', '--cells', '1', contains='pool declaration')
    for flags, message in (
        (['--cells', '9,10', '--frames', '2,3'], 'only one budget'),
        (['--cells', '9', '--cells', '8'], 'duplicate option'),
        (['--cells'], 'natural number'),
        (['--cells', '3,'], 'natural number'),
        (['--draw', '-1'], 'natural number'),
        (['--space', '9'], 'unknown pool option'),
    ):
        rejected(cli, 'explore', source, *flags, contains=message)
    pool = folder / 'empty.v'
    pool.write_text('pool steps 1 cells 0 slots 0 frames 0 {}')
    rejected(cli, 'funding', pool, '--draw', '1', contains='first pool operation')


if __name__ == '__main__':
    os.environ.pop('V_DIAGNOSTICS', None)
    cli = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v'
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        compare_runs(cli, folder)
        owning_allowances(cli, folder)
        linked_binding(cli, folder)
        diagnostics(cli, folder)
        options(cli, folder)
    print('Pool experiments and diagnostic checks passed.')
