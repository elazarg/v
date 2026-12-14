#!/usr/bin/env -S python3 -B
"""Public compatibility includes the vocabulary a client can actually use."""

from pathlib import Path
import sys
import tempfile

from shortlist import LIBRARY, ROOT, invoke, require


def compare(cli, original, candidate, *names, error=None):
    # A bad body is a provider error. Every mismatch below is a *valid*
    # library when checked alone.
    invoke(cli, 'check', candidate)
    result = invoke(cli, 'check', candidate, '--against', original, *names,
                    accept=error is None)
    if error is None:
        require(len(result.splitlines()) == len(names), result)
        for name in names:
            require(f'verified {name} against reference contract' in result, result)
    else:
        require(error in result, result)


def changes(cli, directory):
    original = LIBRARY / 'sample-log.vlib'
    candidate = directory / 'provider.vlib'
    source = original.read_text()
    for old, new, error in (
        ('progress with 1 free_cells;', '', 'missing published progress'),
        ('progress with 1', 'progress with 2', 'cannot prove published progress with 1'),
        ('progress with 1', 'progress with 0', None),
        ('grant <= capacity + count + 10', 'grant <= count + 10 + capacity', None),
        ('count', 'requested', None),
        ('count + 10', 'count + 11', 'different grant'),
        ('frames <= 1', 'frames <= 2', 'different frames'),
        ('net_debit <= 9', 'net_debit <= 10', 'budget on Full'),
        ('appendSamples', 'appendMany', "candidate has no owning function"),
        ('word sample)', 'word sample, word spareWord)', 'expected 2 word parameters'),
    ):
        require(old in source, old)
        candidate.write_text(source.replace(old, new))
        compare(cli, original, candidate, 'appendSamples', error=error)
    compare(cli, original, original, error='select at least one')
    compare(cli, original, original, 'appendSamples', 'appendSamples', error='duplicate function')
    compare(cli, original, original, 'appendSamples', 'lost', error="reference has no owning function")
    legacy = LIBRARY / 'variable-retry.vlib'
    compare(cli, legacy, legacy, 'prepareCapture', error='reference needs an explicit progress')


def vocabulary(cli, directory):
    original, candidate = (directory / f'{name}.vlib' for name in ('old', 'new'))
    public = """exits Status { Ok(array); }
exits Reply { Done(Status); }
own fn send(array) returns Reply
prove { grant <= 3, extra_cells <= 0, frames <= 1; progress with 0 free_cells; } {
  wrap Status.Ok; wrap Reply.Done;
}
"""
    original.write_text(public)
    candidate.write_text(public.replace('exits Status', 'linear Status'))
    compare(cli, original, candidate, 'send', error="visibility for 'Status'")
    candidate.write_text(public.replace('Ok', 'Fine'))
    compare(cli, original, candidate, 'send', error="payloads for 'Status'")

    # The same resolved projection after renaming is insufficient.
    booking = LIBRARY / 'booking.vlib'
    candidate.write_text(booking.read_text().replace('width', 'size'))
    compare(cli, booking, candidate, 'order', error="measure 'Ticket.width'")
    compare(cli, booking, candidate, 'releaseTicket', error="measure 'Ticket.width'")
    candidate.write_text(booking.read_text().replace('spare >= input.width;', ''))
    compare(cli, booking, candidate, 'order', 'releaseTicket', error='spare or measure')
    candidate.write_text(booking.read_text() + 'linear Private { Keep(array); }\n')
    compare(cli, booking, candidate, 'order', 'releaseTicket')

    walk = LIBRARY / 'word-walk.vlib'
    candidate.write_text(walk.read_text())
    compare(cli, walk, candidate, 'startWordWalk', 'advanceWordWalk', 'finishWordWalk')


def shared_types(cli, directory):
    # A tiny source graph represents more than a billion repeated leaves.
    body = []
    name = 'array'
    for level in range(30):
        body.append(f'linear T{level} {{ Pair({name}, {name}); }}')
        name = f'T{level}'
    body.append(f'own fn keep({name}) returns {name} prove {{\n'
                '  grant <= 1, extra_cells <= 0, frames <= 1; progress with 0 free_cells; } {}')
    path = directory / 'tree.vlib'
    path.write_text('\n'.join(body))
    compare(cli, path, path, 'keep')


if __name__ == '__main__':
    cli = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v'
    with tempfile.TemporaryDirectory() as tmp:
        for test in changes, vocabulary, shared_types:
            test(cli, Path(tmp))
    print('Frozen owning interface checks passed.')
