#!/usr/bin/env -S python3 -B
"""Check recovery of partial output and transfer of the pipe endpoint."""

import re
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from library_cases import cli_path
from numbered import CANCEL, RESUME, check_meter, oracle
from pipe import invoke_pipe, save_replay, verify
from shortlist import ROOT, require


SERVICE = ROOT / 'examples' / 'io' / 'redirect.vlib'
HANDLERS = (*RESUME, *CANCEL)


def redirect(cli, alternate, wire=b'', *, policy='reroute', replay=None, extra=()):
    return invoke_pipe(cli, wire, replay=replay, meter=True, width=12, steps=446,
                       frames=2, service=SERVICE, name='numbered',
                       extra=(*HANDLERS, '--recover', policy, '--alternate', alternate, *extra))


def route_meter(result, *, primary, alternate, recoveries, redirected):
    fields = {name.decode(): int(value) for name, value in re.findall(rb'(\w+)=(\d+)', result.stderr)}
    expected = dict(primary=primary, alternate=alternate, recoveries=recoveries,
                    redirected=redirected)
    for name, value in expected.items():
        require(fields.get(name) == value, (name, value, result.stderr))
    return fields


def verify_route(result, path, primary, alternate, wire, *, transfers=1, waits=0):
    verify(result, primary)
    require(path.read_bytes() == alternate, (path, path.read_bytes(), alternate))
    _, lines = oracle(wire)
    route_meter(result, primary=len(primary), alternate=len(alternate), recoveries=transfers,
                redirected=transfers)
    return check_meter(result, wire, primary + alternate, lines, waits)


def check_binary(cli, directory):
    wire = b'\0\xff\r\n\nA'
    expected, _ = oracle(wire)
    # Include both ends and every interior byte boundary, including a partial prefix.
    for boundary in range(len(expected) + 1):
        path = directory / f'live-{boundary}'
        result = redirect(cli, path, wire, extra=('--primary-limit', str(boundary)))
        verify_route(result, path, expected[:boundary], expected[boundary:], wire,
                     transfers=int(boundary < len(expected)))


def check_replay(cli, directory):
    script = directory / 'script.replay'
    alternate = directory / 'replay-output'
    wire = b'\0\xff\nA'
    expected, _ = oracle(wire)
    events = ['read 00', 'write 1', 'wait', 'error', 'wait', 'write 2', 'write 1',
              'read ff', 'write 1', 'read 0a', 'write 1',
              'read 41', 'write 3', 'write 1', 'end']
    result = redirect(cli, alternate, replay=save_replay(script, events))
    verify_route(result, alternate, expected[:1], expected[1:], wire, waits=2)

    alternate = directory / 'swap-output'
    result = redirect(cli, alternate, replay=save_replay(
        script, ['read 00', 'write 1', 'error', 'write 1', 'error', 'write 1', 'write 1',
                 'read ff', 'write 1', 'end']))
    verify_route(result, alternate, b'1 \0\xff', b':', b'\0\xff', transfers=2)

    # Intact can change endpoints before any bytes of the current chunk are sent.
    alternate = directory / 'intact-output'
    result = redirect(cli, alternate, policy='intact', replay=save_replay(
        script, ['read 41', 'write 3', 'error', 'write 1', 'end']))
    verify_route(result, alternate, b'1: ', b'A', b'A')

    # A deterministic primary cap also splits a replay allowance larger than the cap.
    alternate = directory / 'replay-cap-output'
    result = redirect(cli, alternate, replay=save_replay(
        script, ['read 41', 'write 3', 'error', 'write 2', 'write 1', 'end']),
        extra=('--primary-limit', '1'))
    verify_route(result, alternate, b'1', b': A', b'A')


def check_cancellation(cli, directory):
    script = directory / 'script.replay'
    cases = [
        ('intact-abort', 'intact', ['read 41', 'write 1', 'error'], (),
         b'1', b'', 1, 0, 3, b'transport error'),
        ('attempt-quota', 'reroute', ['read 41', 'write 1', 'error', 'wait', 'write 2'],
         ('--attempts', '4'), b'1', b'', 1, 1, 4, b'attempts'),
        ('output-quota', 'reroute',
         ['read 0a', 'error', 'write 3', 'write 1', 'read 41', 'write 3'],
         ('--output-limit', '6'), b'', b'1: \n', 1, 1, 5, b'output limit'),
    ]
    for name, policy, events, extra, primary, other, recoveries, transfers, attempts, message in cases:
        alternate = directory / name
        result = redirect(cli, alternate, policy=policy, replay=save_replay(script, events), extra=extra)
        require(result.returncode != 0 and result.stdout == primary and message in result.stderr,
                (name, result))
        require(alternate.read_bytes() == other, (name, alternate.read_bytes(), other))
        fields = route_meter(result, primary=len(primary), alternate=len(other),
                             recoveries=recoveries, redirected=transfers)
        require(fields['attempts'] == attempts, (name, result.stderr))
        require(b'cancelled=1 held=0' in result.stderr, (name, result.stderr))
        require(fields['needed'] == fields['spent'] + fields['returned'], (name, fields))


def check_admission(cli, directory):
    alternate = directory / 'admission-output'
    command = [cli, 'pipe', SERVICE, 'numbered', *HANDLERS, '--recover', 'reroute',
               '--alternate', alternate, '--width', '12']
    quote = run([*command, '--quote'], capture_output=True, check=True, timeout=10)
    require(quote.stdout == b'grant=446 frames=2 cells=21\n', quote)
    require(not alternate.exists(), quote)
    source_path = directory / 'input'
    source_path.write_bytes(b'A')
    for steps, frames, cells in [(445, 2, 21), (446, 1, 21), (446, 2, 20)]:
        with source_path.open('rb') as source:
            result = run([*command, '--steps', str(steps), '--frames', str(frames),
                          '--cells', str(cells)], stdin=source, capture_output=True, timeout=10)
            require(result.returncode != 0 and not result.stdout and result.stderr
                    and source.tell() == 0 and not alternate.exists(), result)

    verify_route(redirect(cli, alternate, b'A', extra=('--cells', '21', '--primary-limit', '0')),
                 alternate, b'', b'1: A', b'A')
    with source_path.open('rb') as source:
        result = run([*command, '--steps', '446', '--frames', '2'],
                     stdin=source, capture_output=True, timeout=10)
        require(result.returncode != 0 and not result.stdout and result.stderr
                and source.tell() == 0, result)
    require(alternate.read_bytes() == b'1: A', alternate.read_bytes())


def check_capabilities(cli, directory):
    service = directory / 'negative.vlib'
    for declaration, reason in [
        ("own fn fake(array) returns sink { wrap sink.New; }", b"cannot wrap primitive 'sink'"),
        ("linear sink { Fake(array); }", b"duplicate linear type 'sink'"),
        ("own fn fake(array) returns sink {}", b"expected 'sink', found 'array'"),
        ("own fn lose(sink, sink) returns sink {}", b"expected 'sink', found '(sink, sink)'"),
        ("own fn read(sink, array) returns array { take x; }", b'take requires a leading cell'),
        ("own fn duplicate(sink, sink) returns (sink, sink) { reorder (a, b) to (a, a); }",
         b"repeated owner 'a'"),
    ]:
        service.write_text(declaration)
        result = run([cli, 'check', service], capture_output=True, timeout=10)
        require(result.returncode != 0 and reason in result.stderr, (declaration, result))

    # The sink policy also works for a different protocol without a continuation.
    deframe = (SERVICE.parent / 'deframe.vlib').read_text()
    (directory / 'deframe.vlib').write_text(deframe.replace('../library/cobs.vlib', 'cobs.vlib'))
    (directory / 'cobs.vlib').write_text((ROOT / 'examples/library/cobs.vlib').read_text())
    template = """use "deframe.vlib";
exits Result { Retry(sink, sink); Stop(sink, sink); }
own fn decide(sink, sink, word sent, word remaining) returns Result {
  if remaining == 2 {
    reorder (a, b) to (b, a);
    wrap Result.Retry;
  } else { wrap Result.Stop; }
}
"""
    service.write_text(template)
    alternate = directory / 'codec-alternate'
    opts = ('--recover', 'decide', '--alternate', alternate, '--primary-limit', '1')
    result = invoke_pipe(cli, b'\x04abc\0', width=8, service=service, extra=opts, meter=True)
    verify(result, b'a')
    require(alternate.read_bytes() == b'bc', result)
    route_meter(result, primary=1, alternate=2, recoveries=1, redirected=1)
    alternate.unlink()
    for src, message in [
        (template.replace('word sent, word remaining', 'word sent, word remaining, word z'),
         b'must take 2 word arguments'),
        (template.replace('exits Result', 'linear Result'), b'public exits'),
        (template.replace('  if remaining', '  save 1; take x; if remaining'), b'zero free cells'),
        (template.replace('Retry', 'Keep'), b'recovery exits'),
    ]:
        service.write_text(src)
        bad = invoke_pipe(cli, b'\x04abc\0', width=8, service=service, extra=opts)
        require(bad.returncode != 0 and message in bad.stderr and not alternate.exists(), bad)


def check_fixture(cli, directory):
    for policy, written, spent in [('reroute', b': A\n', 245), ('intact', b'', 152)]:
        path = directory / f'fixture-{policy}'
        result = redirect(cli, path, policy=policy, replay=SERVICE.with_suffix('.replay'))
        require((result.returncode == 0) == bool(written), result)
        require(result.stdout == b'1' and path.read_bytes() == written, result)
        fields = route_meter(result, primary=1, alternate=len(written), recoveries=1,
                             redirected=int(bool(written)))
        require(fields['spent'] == spent and fields['opening'] == 423 and
                fields['peak_held'] == 1 and fields['held'] == 0, fields)


def main():
    cli = cli_path(__doc__)
    with TemporaryDirectory() as directory:
        directory = Path(directory)
        check_binary(cli, directory)
        check_replay(cli, directory)
        check_cancellation(cli, directory)
        check_admission(cli, directory)
        check_capabilities(cli, directory)
        check_fixture(cli, directory)
    print('Redirect pipe checks passed.')


if __name__ == '__main__':
    main()
