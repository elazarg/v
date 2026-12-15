#!/usr/bin/env -S python3 -B
"""Check binary and replay execution of the COBS deframe service."""

import re
from pathlib import Path
from random import Random
from select import select
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

from cobs import encode
from library_cases import cli_path
from shortlist import ROOT, require


SERVICE = ROOT / 'examples' / 'io' / 'deframe.vlib'
TRANSFORM = """\
export Action, invert;

exits Action {
  Read(array, (array, array));
  Write(array, (array, array));
  Reject(array, (array, array));
  End(array, (array, array));
}

own fn invert(array, (array, array), word event) returns Action
prove {
  grant <= 100, extra_cells <= 0, frames <= 2, growth <= 0;
  progress with 0 free_cells;
} {
  if event == 256 {
    wrap Action.End;
  } else {
    borrow first.setLength();
    reorder (state, (output, workspace)) to (output, (state, workspace));
    borrow first.setByte(255 - event);
    reorder (output, (state, workspace)) to (state, (output, workspace));
    wrap Action.Write;
  }
}

fn setLength(mut array state) steps infer {
  if index slot = 0 in state { store state[slot] 1; }
}

fn setByte(mut array output, word byte) steps infer {
  if index slot = 0 in output { store output[slot] byte; }
}
"""


def invoke_pipe(cli, wire=b'', *, replay=None, meter=False, width=512,
                steps=1_000_000, frames=8, service=SERVICE, name='deframe', extra=()):
    command = [cli, 'pipe', service, name, '--width', str(width),
               '--steps', str(steps), '--frames', str(frames)]
    if replay is not None:
        command.extend(['--replay', replay])
    if meter:
        command.append('--meter')
    command.extend(extra)
    return run(command, input=wire, capture_output=True, timeout=30)


def wire_frame(payload):
    return bytes(encode(payload)) + b'\0'


def read_events(wire):
    return [f'read {byte:02x}' for byte in wire]


def save_replay(path, events):
    path.write_text('\n'.join(events) + '\n', encoding='ascii')
    return path


def verify(result, expected):
    require(result.returncode == 0, result.stderr)
    require(result.stdout == expected, (result.stdout, expected))


def meter_fields(result, **checks):
    lines = [line for line in result.stderr.splitlines() if b'needed=' in line]
    require(len(lines) == 1, result.stderr)
    fields = {name.decode(): int(value) for name, value in re.findall(rb'(\w+)=(\d+)', lines[0])}
    for name, expected in checks.items():
        require(fields.get(name) == expected, (name, expected, lines[0]))
    require(fields.get('spent', 0) > 0, lines[0])
    require(fields['needed'] == fields['spent'] + fields['returned'] + fields['held'], fields)
    return fields


def counters(result, *, read, written, rejected, waits):
    require(len(result.stderr.splitlines()) == 1, result.stderr)
    fields = meter_fields(result, read=read, written=written, rejected=rejected, waits=waits, held=0)
    require(fields['attempts'] >= read + waits + 1, fields)
    return fields['spent']


def check_binary(cli):
    rng = Random(20261215)
    payloads = [b'', b'\0\xff\0', b'x' * 253, b'x' * 254, b'x' * 255,
                bytes(range(256)), b'x' * 508]
    payloads.extend(bytes(rng.randrange(256) for _ in range(rng.randrange(120)))
                    for _ in range(20))
    wire = b''.join(map(wire_frame, payloads))
    expected = b''.join(payloads)
    unmetered = invoke_pipe(cli, wire)
    verify(unmetered, expected)
    require(unmetered.stderr == b'', unmetered.stderr)
    metered = invoke_pipe(cli, wire, meter=True)
    verify(metered, expected)
    counters(metered, read=len(wire), written=len(expected), rejected=0, waits=0)


def check_recovery(cli, path):
    # Include the exact width, one byte over it, both forms of truncated EOF,
    # and valid frames immediately after rejected delimiters.
    width = 8
    segments = [
        (b'\0', b''),
        (b'\x04xy\0', b''),
        (wire_frame(b'\0\xffabc\0d'), b'\0\xffabc\0d'),
        (wire_frame(b'abcdefgh'), b''),
        (wire_frame(b'\0X'), b'\0X'),
        (wire_frame(b''), b''),
        (wire_frame(b'last'), b'last'),
        (b'\x02Z', b''),
    ]
    expected = b''.join(payload for _, payload in segments)
    wire = b''.join(chunk for chunk, _ in segments)
    binary = invoke_pipe(cli, wire, width=width, meter=True)
    verify(binary, expected)
    spent = counters(binary, read=len(wire), written=len(expected), rejected=4, waits=0)

    events = []
    for chunk, payload in segments:
        events.extend(read_events(chunk))
        if payload:
            events.append(f'write {len(payload)}')
    replay = invoke_pipe(cli, replay=save_replay(path, [*events, 'end']), width=width, meter=True)
    verify(replay, expected)
    require(counters(replay, read=len(wire), written=len(expected), rejected=4, waits=0) == spent,
            replay.stderr)

    events = ['wait']
    for chunk, payload in segments:
        events.extend(read_events(chunk))
        if payload:
            events.extend(['wait', 'write 1', 'wait', 'write 999'])
    replay = invoke_pipe(cli, replay=save_replay(path, [*events, 'end']), width=width, meter=True)
    verify(replay, expected)
    require(counters(replay, read=len(wire), written=len(expected), rejected=4, waits=7) == spent,
            replay.stderr)

    for wire, rejected in ((b'', 0), (b'\xff' + b'x' * width, 1)):
        binary = invoke_pipe(cli, wire, width=width, meter=True)
        verify(binary, b'')
        counters(binary, read=len(wire), written=0, rejected=rejected, waits=0)


def check_transform(cli, directory):
    service = directory / 'invert.vlib'
    service.write_text(TRANSFORM, encoding='ascii')
    wire = bytes(range(256))
    expected = wire[::-1]
    binary = invoke_pipe(cli, wire, width=8, meter=True, service=service, name='invert')
    verify(binary, expected)
    counters(binary, read=len(wire), written=len(expected), rejected=0, waits=0)


def check_failures(cli, path):
    pending = read_events(wire_frame(b'ab'))
    for events in ([], ['read ff'], ['read f', 'end'], ['read gg', 'end'],
                   ['write 1', 'end'], ['unknown', 'end'], ['end', 'read 01'],
                   [*pending, 'end'], [*pending, 'read 01', 'end'],
                   [*pending, 'write 1', 'read 01', 'end']):
        result = invoke_pipe(cli, replay=save_replay(path, events))
        require(result.returncode != 0 and result.stderr, (events, result))

    wire = wire_frame(b'output')
    # The service calls decoder helpers, so one frame cannot admit it.
    for limits in ({'steps': 1}, {'frames': 1}):
        result = invoke_pipe(cli, wire, **limits)
        require(result.returncode != 0 and result.stderr and result.stdout == b'', (limits, result))


def check_budget(cli, path):
    fixture = SERVICE.with_name('backpressure.replay')
    quote = run([cli, 'pipe', SERVICE, 'deframe', '--width', '8', '--quote'],
                capture_output=True, check=True, timeout=10)
    require(quote.stdout == b'grant=2525 frames=2 cells=23\n', quote)
    result = invoke_pipe(cli, replay=fixture, width=8, steps=2525, frames=2, meter=True,
                         extra=['--attempts', '13', '--output-limit', '3'])
    verify(result, b'A\0B')
    require(counters(result, read=8, written=3, rejected=1, waits=2) == 986, result.stderr)
    require(b'attempts=13 ' in result.stderr, result.stderr)
    # Blocked polls consume attempts. The next write cannot cross the limit.
    for option, limit, visible in [('--attempts', '8', b'A'), ('--output-limit', '2', b'')]:
        result = invoke_pipe(cli, replay=fixture, width=8, extra=[option, limit])
        require(result.returncode != 0 and result.stdout == visible, result)
    for bad in (['error'], ['read 01', 'error'], [*read_events(wire_frame(b'ab')), 'write 0']):
        result = invoke_pipe(cli, replay=save_replay(path, bad))
        require(result.returncode != 0 and not result.stdout, result)
    failed = [*read_events(wire_frame(b'ab')), 'write 1', 'error']
    result = invoke_pipe(cli, replay=save_replay(path, failed))
    require(result.returncode != 0 and result.stdout == b'a' and b'transport error' in result.stderr, result)

    # An underfunded driver must leave even the first input byte unread.
    path.write_bytes(wire_frame(b'ab'))
    with path.open('rb') as source:
        result = run([cli, 'pipe', SERVICE, 'deframe', '--width', '8', '--steps', '2524',
                      '--frames', '2'], stdin=source, capture_output=True, timeout=10)
        require(result.returncode != 0 and b'2525 steps' in result.stderr and source.tell() == 0,
                result)


def check_protocol(cli, directory):
    service = directory / 'protocol.vlib'
    # A consumed byte and a completed dispatch survive rejection of the
    # returned buffers. EOF is also a dispatch, but consumes no byte.
    for wire, body, message, spent in [
            (b'a', 'first { trim 1; match { ok {} short {} } } wrap Action.End;',
             b'changed buffer shape', 7),
            (b'', 'wrap Action.Read;', b'Read after EOF', 2)]:
        service.write_text('exits Action { Read(array, array); End(array, array); }\n'
                           'own fn bad(array, array, word event) returns Action { ' + body + ' }')
        result = invoke_pipe(cli, wire, service=service, name='bad', meter=True)
        require(result.returncode != 0 and not result.stdout and message in result.stderr, result)
        meter_fields(result, read=len(wire), attempts=1, spent=spent, held=0, written=0)

    for old, new, message in [
            ('exits Action', 'linear Action', b'public exits'),
            ('store state[slot] 1', 'store state[slot] 9', b'output length'),
            ('255 - event', '256', b'not a byte'),
            ('wrap Action.End', 'wrap Action.Read', b'Read after EOF'),
            ('wrap Action.End', 'first { trim 1; match { ok {} short {} } } wrap Action.End',
             b'changed buffer shape')]:
        service.write_text(TRANSFORM.replace(old, new))
        wire = b'' if old == 'wrap Action.End' else b'x'
        result = invoke_pipe(cli, wire, width=8, service=service, name='invert')
        require(result.returncode != 0 and not result.stdout and message in result.stderr, result)
    # Dispatch depends on the public labels, even for a smaller reordered row.
    row = TRANSFORM[TRANSFORM.index('  Read('):TRANSFORM.index('}')]
    service.write_text(TRANSFORM.replace(row, '  End(array, (array, array));\n'
                                             '  Write(array, (array, array));\n'))
    verify(invoke_pipe(cli, b'\x00\xff', service=service, name='invert'), b'\xff\x00')
    service.write_text(TRANSFORM.replace('Write(', 'Unrecognized(')
                       .replace('Action.Write', 'Action.Unrecognized'))
    bad = invoke_pipe(cli, service=service, name='invert')
    require(b"unexpected pipe exit 'Unrecognized'" in bad.stderr and bad.returncode != 0, bad)
    # A final Write must drain completely before EOF closes the session.
    service.write_text(TRANSFORM.replace('wrap Action.End;', 'wrap Action.Write;'))
    path = save_replay(directory / 'last.replay', ['read 00', 'write 1', 'end', 'wait', 'write 1'])
    verify(invoke_pipe(cli, replay=path, service=service, name='invert'), b'\xff\xff')


def check_live(cli):
    # The first complete frame must be visible while stdin is still open.
    command = [cli, 'pipe', SERVICE, 'deframe', '--width', '8', '--steps', '2525', '--frames', '2']
    with Popen(command, stdin=PIPE, stdout=PIPE, stderr=PIPE) as proc:
        try:
            proc.stdin.write(wire_frame(b'x'))
            proc.stdin.flush()
            require(select([proc.stdout], [], [], 10)[0] and proc.stdout.read(1) == b'x',
                    'no output before EOF')
            require(proc.communicate(wire_frame(b'y'), timeout=10) == (b'y', b''), 'second frame')
            require(proc.returncode == 0, proc.returncode)
        finally:
            if proc.poll() is None:
                proc.kill()


def main():
    cli = cli_path(__doc__)
    check_binary(cli)
    with TemporaryDirectory() as directory:
        directory = Path(directory)
        path = directory / 'pipe.replay'
        check_recovery(cli, path)
        check_failures(cli, path)
        check_transform(cli, directory)
        check_budget(cli, path)
        check_protocol(cli, directory)
    check_live(cli)
    print('Pipe checks passed.')


if __name__ == '__main__':
    main()
