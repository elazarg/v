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
    compare(cli, original, original, 'appendSamples', 'lost', error="reference has no public function")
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


def streams(cli, directory):
    capture = LIBRARY / 'sample-capture.vlib'
    compare(cli, capture, capture, 'captureBatch', 'captureWithChecksum')
    checked = invoke(cli, 'check', capture)
    require('  uses contract captureBatch' in checked, checked)
    compare(cli, capture, capture, 'captureSamples', error='reference needs a published')
    original = ROOT / 'trials/10-print/A/gate.vlib'
    other = ROOT / 'trials/10-print/B/gate.vlib'
    compare(cli, original, other, 'stage')
    compare(cli, other, original, 'stage')
    candidate = directory / 'candidate.vlib'
    source = other.read_text()
    for old, new, error in (
        ('stageImpl', 'otherBody', None),
        ('limit', 'maximum', None),
        ('48*n + 32', '32 + n*48', None),
        ('48*n + 32', '48*n + 31', 'different steps'),
        ('48*n + 32', '48*n + 33', 'different steps'),
        ('frames 3', 'frames 4', 'different frames'),
        ('at_most 5 =', 'at_most 6 =', 'different refusal'),
    ):
        require(old in source, old)
        candidate.write_text(source.replace(old, new))
        compare(cli, original, candidate, 'stage', error=error)
    # bits(n) and n+1 have the same convenient affine upper bound.
    # Their actual prices can differ, even with the same refusal cap.
    candidate.write_text(source.replace('48*n + 32', '47*n + 31 + bits(n)'))
    compare(cli, original, candidate, 'stage', error='different steps')
    raw = source.split('contract fn')[0].replace('stageImpl', 'stage')
    candidate.write_text(raw)
    compare(cli, original, candidate, 'stage', error='candidate needs a published')
    candidate.write_text(source.replace(' returns word steps infer {\n  for stageItem', ' steps infer {\n  for stageItem')
                         .replace('  return call stageScan(stageDst);', '')
                         .replace('word limit) returns word', 'word limit)'))
    compare(cli, original, candidate, 'stage', error='different return types')
    # Both word slots are well typed. Only their positions distinguish
    # which one controls preallocation.
    pair = directory / 'pair.vlib'
    expanded = source.replace('word stageLimit) returns word', 'word stageLimit, word other) returns word')
    expanded = expanded.replace('word limit) returns word', 'word limit, word unused) returns word')
    pair.write_text(expanded)
    compare(cli, original, pair, 'stage', error='expected 1 word parameters')
    candidate.write_text(expanded.replace('word stageLimit, word other', 'word other, word stageLimit')
                         .replace('word limit, word unused', 'word unused, word limit'))
    compare(cli, pair, candidate, 'stage', error='different cap parameter')


def fixed_edits(cli, directory):
    reference = directory / 'fixed.vlib'
    candidate = directory / 'other.vlib'
    public = """
      fn edit(mut array dst, word amount) steps at_most 8*n + 10 {
        for x in dst { set x = x + amount; }
      }
    """
    reference.write_text(public)
    for body, error in (
        ('for v in dst { set v = v - amount; }', None),
        ('try reserve dst else return; push dst amount;', 'may grow or refuse'),
        ('call helper(dst);', 'needs 2 frames'),
    ):
        candidate.write_text('fn helper(mut array a) steps infer {}\n' +
                             f'fn edit(mut array dst, word amount) steps infer {{ {body} }}')
        compare(cli, reference, candidate, 'edit', error=error)

    # A client that needs the word-dependent price cannot rely on the
    # larger length-only bound. Publishing a uniform cap is explicit.
    limited = public.replace('at_most 8*n + 10', 'infer').replace('in dst', 'in dst limit amount')
    reference.write_text(limited)
    compare(cli, reference, reference, 'edit', error='word-dependent price')

    reference = LIBRARY / 'gather.vlib'
    source = reference.read_text()
    for old, new, error in (
        ('offsets', 'positions', None),
        ('array table)', 'array table, array extra)', 'expected 2 shared readers'),
        ('array table)', 'array table, word extra)', 'expected 0 word parameters'),
        ('steps infer', 'steps at_most 26*n + 13', 'cannot prove'),
        ('return written;', 'return 0;', None),
    ):
        candidate.write_text(source.replace(old, new))
        compare(cli, reference, candidate, 'gather', error=error)
    candidate.write_text(source.replace(' returns word', '').replace('return written;', 'return;'))
    compare(cli, reference, candidate, 'gather', error='different return types')
    candidate.write_text("""
      fn gather(mut array dst, array offsets, array table) returns word steps infer {
        for v in table { emit dst v; }
        return 0;
      }
    """)
    compare(cli, reference, candidate, 'gather', error='needs a fixed edit')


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
    invoke(cli, 'check', path, '--against', path, '--opaque', 'keep')


if __name__ == '__main__':
    cli = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v'
    with tempfile.TemporaryDirectory() as tmp:
        for test in changes, vocabulary, shared_types, streams, fixed_edits:
            test(cli, Path(tmp))
    print('Owning, capped stream and fixed edit interface checks passed.')
