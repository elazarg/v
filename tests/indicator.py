#!/usr/bin/env -S python3 -B
"""Compare the indicator handler with a Python model over live and replayed I/O."""

from pathlib import Path
from random import Random
from select import select
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

from library_cases import cli_path
from pipe import meter_fields, save_replay, verify
from shortlist import ROOT, invoke, require


SERVICE = ROOT / 'examples' / 'io' / 'indicator.vlib'
REPLAY = SERVICE.with_suffix('.replay')
SAMPLE = bytes([31, 30, 44, 101, 45, 29, 255, 32, 254, 30])


def command(cli, *, width=2, steps=82, frames=2, cells=8):
    return [cli, 'pipe', SERVICE, 'indicator', '--width', str(width),
            '--steps', str(steps), '--frames', str(frames), '--cells', str(cells)]


def indicator(cli, wire=b'', *, extra=(), **budgets):
    return run([*command(cli, **budgets), '--meter', *extra], input=wire,
               capture_output=True, timeout=15)


def oracle(wire):
    lit = False
    commands = []
    rejected = 0
    for reading in wire:
        if reading in (254, 255):
            commands.append(b'0\n' if reading == 254 else b'!\n')
            lit = False
        elif reading > 100:
            rejected += 1
        else:
            next_state = reading < (45 if lit else 31)
            if lit != next_state:
                commands.append(b'1\n' if next_state else b'0\n')
            lit = next_state
    if lit:
        commands.append(b'0\n')
    return b''.join(commands), rejected


def expected_work(wire):
    # Four immediate tests and a return on the longest path through
    # nextCommand. A fault stops at the first test and reset at the second.
    # The handler's reject, read and write paths have distinct base costs.
    lit, work = False, 0
    for event in (*wire, 256):
        if 100 < event < 254:
            work += 33
            continue
        tests = 1 if event == 255 else 2 if event == 254 else 4
        after = event < (45 if lit else 31)
        write = (after != lit or event in (254, 255))
        work += (76 if write else 55) + tests + 2
        lit = after
    return work


def check_sequences(cli):
    rng = Random(20261215)
    all_bytes = b''.join(bytes([254, event, 45, 30, event, 45]) for event in range(256))
    for wire in (b'', b'\x1e', b'\x1f', SAMPLE, all_bytes, rng.randbytes(2048),
                 b'\x1e' + bytes([31, 44]) * 400 + b'\x2d'):
        expected, rejected = oracle(wire)
        result = indicator(cli, wire)
        verify(result, expected)
        fields = meter_fields(result, read=len(wire), written=len(expected), rejected=rejected,
                              waits=0, held=0, peak_held=0,
                              attempts=len(wire) + 1 + len(expected) // 2)
        require(fields['needed'] <= 82 * (len(wire) + 1), fields)
        require(fields['spent'] == expected_work(wire), fields)

    narrow = indicator(cli, SAMPLE, width=1)
    verify(narrow, b'')
    meter_fields(narrow, read=len(SAMPLE), written=0, rejected=len(SAMPLE))


def check_replay(cli, path):
    expected, rejected = oracle(SAMPLE)
    live = indicator(cli, SAMPLE)
    replay = indicator(cli, extra=('--replay', REPLAY, '--attempts', '23', '--output-limit', '14'))
    verify(live, expected)
    verify(replay, expected)
    live_fields = meter_fields(live, attempts=18, waits=0, spent=expected_work(SAMPLE))
    replay_fields = meter_fields(replay, attempts=23, waits=4, read=len(SAMPLE),
                                 written=len(expected), rejected=rejected)
    for key in ('needed', 'spent', 'returned', 'held', 'opening'):
        require(live_fields[key] == replay_fields[key], (key, live_fields, replay_fields))

    truncated = indicator(cli, extra=('--replay', REPLAY, '--attempts', '6'))
    require(truncated.returncode != 0 and truncated.stdout == b'1' and
            b'exhausted 6 transport attempts' in truncated.stderr, truncated)
    meter_fields(truncated, attempts=6, read=2, written=1, waits=3, held=0)

    limited = indicator(cli, extra=('--replay', REPLAY, '--output-limit', '13'))
    require(limited.returncode != 0 and limited.stdout == expected[:-2] and
            b'output limit' in limited.stderr, limited)
    meter_fields(limited, read=len(SAMPLE), written=12, held=0)

    for stop, message in [('error', b'transport error'),
                          ('read 2d', b'drain pending output before reading')]:
        pending = save_replay(path, ['read 1e', 'write 1', stop])
        failed = indicator(cli, extra=('--replay', pending))
        require(failed.returncode != 0 and failed.stdout == b'1' and
                message in failed.stderr, failed)
        meter_fields(failed, read=1, written=1, held=0)


def check_admission(cli, source):
    result = run([cli, 'pipe', SERVICE, 'indicator', '--width', '2', '--quote'],
                 capture_output=True, timeout=15)
    verify(result, b'grant=82 frames=2 cells=8\n')
    tight = source.with_suffix('.vlib')
    tight.write_text(SERVICE.read_text().replace('grant <= 82', 'grant <= 81'))
    msg = invoke(cli, 'check', tight, accept=False)
    require('cannot prove 82 ≤ 81' in msg, msg)
    source.write_bytes(SAMPLE)
    for budget, message in [({'steps': 81}, b'steps per event'),
                            ({'frames': 1}, b'frames'), ({'cells': 7}, b'cells')]:
        with source.open('rb') as stream:
            result = run(command(cli, **budget), stdin=stream, capture_output=True, timeout=15)
            require(result.returncode != 0 and result.stdout == b'' and stream.tell() == 0 and
                    message in result.stderr, (budget, result))


def check_live(cli):
    with Popen(command(cli), stdin=PIPE, stdout=PIPE, stderr=PIPE, bufsize=0) as proc:
        try:
            proc.stdin.write(b'\x1e')
            require(select([proc.stdout], [], [], 10)[0] and proc.stdout.read(2) == b'1\n',
                    'The on command must arrive while stdin is open.')
            require(proc.communicate(b'\x2c', timeout=10) == (b'0\n', b''),
                    'The lamp stays on in the dead band and turns off at EOF.')
            require(proc.returncode == 0, proc.returncode)
        finally:
            if proc.poll() is None:
                proc.kill()


def main():
    cli = cli_path(__doc__)
    check_sequences(cli)
    check_live(cli)
    with TemporaryDirectory() as directory:
        check_replay(cli, Path(directory) / 'pending.replay')
        check_admission(cli, Path(directory) / 'input.bin')
    print('Indicator pipe checks passed.')


if __name__ == '__main__':
    main()
