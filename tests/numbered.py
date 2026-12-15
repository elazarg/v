#!/usr/bin/env -S python3 -B
"""Check binary and replay execution of the deferred numbered-line service."""

import re
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from library_cases import cli_path
from pipe import counters, invoke_pipe, meter_fields, save_replay, verify
from shortlist import ROOT, require


SERVICE = ROOT / 'examples' / 'io' / 'numbered.vlib'
REPLAY = SERVICE.with_suffix('.replay')
RESUME = ('--resume', 'resumeLine')
CANCEL = ('--cancel', 'cancelLine')


def numbered(cli, wire=b'', *, extra=(), **options):
    return invoke_pipe(cli, wire, width=12, steps=450, frames=2, service=SERVICE,
                       name='numbered', extra=(*RESUME, *CANCEL, *extra), **options)


def oracle(wire):
    if not wire:
        return b'', 0
    lines = wire.split(b'\n')
    if not lines[-1]:
        lines.pop()
    out = bytearray()
    for number, line in enumerate(lines, 1):
        out.extend(f'{number}: '.encode('ascii'))
        out.extend(line)
        if number < len(lines) or wire.endswith(b'\n'):
            out.append(10)
    return bytes(out), len(lines)


def check_meter(result, wire, expected, lines, waits):
    spent = counters(result, read=len(wire), written=len(expected), rejected=0, waits=waits)
    fields = {name.decode(): int(value) for name, value in re.findall(rb'(\w+)=(\d+)', result.stderr)}
    values = dict(resumed=lines, cancelled=0, held=0, peak_held=int(lines != 0))
    for name, value in values.items():
        require(fields.get(name) == value, (name, value, result.stderr))
    return spent


def check_binary(cli):
    random = Random(20261215)
    for wire in [b'', b'\n', b'\r\n\r', b'\0\xff', bytes(range(256)), b'\n' * 102,
                 bytes(random.randrange(256) for _ in range(1024))]:
        expected, lines = oracle(wire)
        result = numbered(cli, wire, meter=True)
        verify(result, expected)
        check_meter(result, wire, expected, lines, waits=0)
    unmetered = numbered(cli, b'last\n')
    verify(unmetered, b'1: last\n')
    require(not unmetered.stderr, unmetered.stderr)


def check_replay(cli, path):
    wire = b'\0\xff\n\nA'
    expected, lines = oracle(wire)
    binary = numbered(cli, wire, meter=True)
    verify(binary, expected)
    spent = check_meter(binary, wire, expected, lines, waits=0)
    replay = numbered(cli, replay=REPLAY, meter=True,
                      extra=('--attempts', '19', '--output-limit', str(len(expected))))
    verify(replay, expected)
    require(check_meter(replay, wire, expected, lines, waits=3) == spent, replay.stderr)
    require(b'attempts=19 ' in replay.stderr and b'opening=895' in replay.stderr, replay.stderr)
    require(b'opening=895' in binary.stderr, binary.stderr)

    for events, extra, visible, message in [
        (['read 41', 'write 1', 'wait', 'write 2'], ('--attempts', '3'), b'1', b'attempts'),
        (['read 41', 'write 1', 'error'], (), b'1', b'transport error'),
        (['read 41', 'write 1', 'read 42', 'end'], (), b'1', b''),
        (['read 41', 'write 1', 'end'], (), b'1', b''),
        (['read 41', 'write 3', 'write 1', 'end'], ('--output-limit', '2'), b'', b'output limit'),
    ]:
        result = numbered(cli, replay=save_replay(path, events), meter=True, extra=extra)
        require(result.returncode != 0 and result.stdout == visible and message in result.stderr,
                (events, result))
        require(b'cancelled=1 held=0' in result.stderr, result.stderr)
        require(b'opening=423' in result.stderr, result.stderr)
        if message == b'transport error':
            require(b'attempts=3 ' in result.stderr, result.stderr)

    result = numbered(cli, replay=REPLAY, extra=('--output-limit', '3'))
    require(result.returncode != 0 and result.stdout == b'1: ' and b'output limit' in result.stderr,
            result)


def check_missing_exports(cli):
    for extra in ((), RESUME, CANCEL):
        result = invoke_pipe(cli, b'A', width=12, steps=450, frames=2, service=SERVICE,
                             name='numbered', extra=extra)
        require(result.returncode != 0 and not result.stdout and result.stderr, (extra, result))


def check_admission(cli, folder):
    result = run([cli, 'pipe', SERVICE, 'numbered', *RESUME, *CANCEL, '--width', '12', '--quote'],
                 check=True, capture_output=True, timeout=10)
    require(result.stdout == b'grant=446 frames=2 cells=19\n', result)
    for option in ({'steps': 445}, {'frames': 1}, {'cells': 18}, {'cells': 19}):
        args = ['--cells', str(option.get('cells', 19))]
        result = invoke_pipe(cli, b'A', width=12, service=SERVICE, name='numbered',
                             steps=option.get('steps', 446), frames=option.get('frames', 2),
                             extra=[*RESUME, *CANCEL, *args])
        if option == {'cells': 19}:
            verify(result, b'1: A')
        else:
            require(result.returncode != 0 and not result.stdout, (option, result))
    # The nominal payload and return types matter even for an empty input.
    for extra in [(*RESUME, '--cancel', 'resumeLine'), ('--resume', 'cancelLine', *CANCEL)]:
        result = invoke_pipe(cli, service=SERVICE, name='numbered', extra=extra)
        require(result.returncode != 0 and b'must take' in result.stderr, result)

    source = SERVICE.read_text()
    path = folder / 'bad.vlib'
    # Both callbacks consume the saved byte. A bad returned owner must
    # retain the receipt and cannot trigger a second cleanup.
    for callback in ('resumeLine', 'cancelLine'):
        start = source.index('own fn ' + callback)
        resume = callback == 'resumeLine'
        body = source.index('  reorder', start)
        insert = source.index('  wrap Action.Write;' if resume else '\n}', body)
        path.write_text(source[:source.index('prove', start)] + '{\n' + source[body:insert]
                        + '\n  first { trim 1; match { ok {} short {} } }\n' + source[insert:])
        result = invoke_pipe(cli, b'A', width=12, service=path, name='numbered', meter=True,
                             extra=(*RESUME, *CANCEL, '--attempts', '2' if resume else '1'))
        require(result.returncode != 0 and result.stdout == (b'1: ' if resume else b''), result)
        require((b'changed buffer shape' if resume else b'failed to restore') in result.stderr, result)
        meter_fields(result, read=1, written=3 if resume else 0, attempts=2 if resume else 1,
                     resumed=int(resume), cancelled=int(not resume), held=0, peak_held=1)

    # A malformed More still owns the suspended byte during validation.
    for n in [0, 13]:
        path.write_text(source.replace('recordPrefix(line, size);', f'recordPrefix(line, {n});'))
        result = invoke_pipe(cli, b'A', width=12, service=path, name='numbered',
                             extra=(*RESUME, *CANCEL), meter=True)
        require(result.returncode != 0 and not result.stdout and
                b'cancelled=1 held=0' in result.stderr, result)

    # Aborting a full session must not require finding another free cell.
    # Here cancellation attempts a save before consuming the delayed byte.
    a = source.index('own fn cancelLine')
    b = source.index('  reorder', a)
    path.write_text(source[:source.index('prove', a)] + '{\n  save 0; take unused;\n' + source[b:])
    result = invoke_pipe(cli, b'A', width=12, service=path, name='numbered',
                         extra=(*RESUME, *CANCEL))
    require(result.returncode != 0 and b"must make progress with zero free cells" in result.stderr
            and not result.stdout, result)

    # Even a branch never reached on this input must be funded before reading.
    # Make cleanup alone more expensive than the entry function.
    path.write_text(source[:source.index('prove', a)] + '{\n' + '  word x = 0;\n' +
                    ''.join(f'  word x{i} = x + 1;\n' for i in range(170)) + source[b:])
    result = invoke_pipe(cli, b'A', width=12, steps=450, service=path, name='numbered',
                         extra=(*RESUME, *CANCEL))
    require(result.returncode != 0 and b'steps per event' in result.stderr
            and not result.stdout, result)

    # A continuation may suspend again. Every More must drain a positive
    # prefix, so a finite transport budget can always stop the producer.
    a = source.index('own fn resumeLine')
    b = source.index('own fn cancelLine')
    path.write_text(source[:a] + """own fn resumeLine(array, (array, Deferred)) returns Action {
  wrap Action.More;
}
""" + source[b:])
    result = invoke_pipe(cli, b'A', width=12, service=path, name='numbered',
                         extra=(*RESUME, *CANCEL, '--attempts', '3'), meter=True)
    require(result.returncode != 0 and result.stdout == b'1: 1: ' and
            b'resumed=2 cancelled=1 held=0' in result.stderr, result)


def main():
    cli = cli_path(__doc__)
    check_binary(cli)
    with TemporaryDirectory() as directory:
        check_replay(cli, Path(directory) / 'numbered.replay')
        check_admission(cli, Path(directory))
    check_missing_exports(cli)
    print('Numbered pipe checks passed.')


if __name__ == '__main__':
    main()
