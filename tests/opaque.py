#!/usr/bin/env -S python3 -B
"""Compare named resource contracts under different owner representations."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


BOOKING = LIBRARY / 'booking.vlib'
EARLY = ROOT / 'tests/modules/provider.vlib'
BOTH = ('order', 'releaseTicket')


def compare(cli, ref, other, names=BOTH, error=None):
    invoke(cli, 'check', other)  # Every negative control is a valid provider.
    result = invoke(cli, 'check', other, '--against', ref, '--opaque', *names,
                    accept=error is None)
    if error is not None:
        require(error in result, (names, error, result))
    else:
        require(len(result.splitlines()) == len(names), result)
        for name in names:
            require(f'verified {name} against opaque resource contract' in result, result)


def controls(cli, folder):
    compare(cli, BOOKING, EARLY)
    compare(cli, EARLY, BOOKING)
    # Exact replacement still refuses to cast a pending ticket to an array.
    for name in BOTH:
        msg = invoke(cli, 'check', EARLY, '--against', BOOKING, name, accept=False)
        require("changed constructors or payloads for 'Ticket'" in msg, msg)
    for names, error in [((), 'select at least one'), (('order', 'order'), 'duplicate function'),
                         (('order', 'lost'), 'reference has no public owning function'),
                         (('#1.order',), 'public owning function')]:
        compare(cli, BOOKING, EARLY, names, error)

    candidate = folder / 'changed.vlib'
    source = EARLY.read_text()
    for old, new, error in [
            ('Ready', 'Granted', 'public constructors or payloads'),
            ('Ready(Ticket); Refused(array);', 'Refused(array); Ready(Ticket);', 'public constructors'),
            ('Ticket', 'Voucher', 'public constructors or payloads'),
            ('measure width = spare;', 'measure extent = spare;', "missing public measure 'Ticket.width'"),
            ('on Ready measure width >= width;', '', 'spare or measure'),
            ('spare >= input.width;', '', 'spare or measure'),
            ('width >= width;', 'width >= 0;', 'spare or measure'),
            ('grant <= 2,', 'grant <= 3,', 'different grant'),
            ('progress with 0', 'progress with 1', 'cannot prove published progress'),
            ('progress with 0 free_cells;', '', 'missing published progress'),
            ('3*width + 6', '3*width + 7', 'different amortized budget'),
            ('slots <= width;', 'slots <= 2*width;', 'different amortized budget'),
            ('amortized steps <= 2, slots <= 0;', '', 'different amortized budget')]:
        require(old in source, old)
        changed = source.replace(old, new).replace('releaseVoucher', 'releaseTicket')
        if 'extent' in changed:
            changed = changed.replace('measure width >=', 'measure extent >=').replace('input.width', 'input.extent')
        candidate.write_text(changed)
        compare(cli, BOOKING, candidate, error=error)

    # Parameter spelling is local. The position paying for a named floor is public.
    candidate.write_text(source.replace('word width', 'word n').replace('reserve width', 'reserve n')
                         .replace(' + width', ' + n').replace('3*width', '3*n')
                         .replace('<= width;', '<= n;').replace('>= width;', '>= n;'))
    compare(cli, BOOKING, candidate)

    # A stricter progress allowance is safe in one direction.
    candidate.write_text(source.replace('progress with 0', 'progress with 1'))
    compare(cli, candidate, BOOKING)
    compare(cli, BOOKING, LIBRARY / 'prepare.vlib', error='candidate has no public owning function')


def nested(cli, folder):
    # Give both providers room for a second private wrapper. Only one uses
    # it, so the underlying path of Ticket.width really changes.
    def padded(path):
        return (path.read_text().replace('width + 6', 'width + 7')
                .replace('grant <= 2,', 'grant <= 3,').replace('steps <= 2,', 'steps <= 3,'))

    source = (ROOT / 'tests/modules/nested.vlib').read_text()
    ref = folder / 'reference.vlib'
    ref.write_text(padded(BOOKING))
    candidate = folder / 'booking.vlib'
    candidate.write_text(source)
    compare(cli, ref, candidate)
    compare(cli, candidate, ref)
    # Inner is private to the second provider. A client cannot name
    # that type, and a local definition must never capture its projection.
    consumer = folder / 'consumer.vlib'
    consumer.write_text('use "booking.vlib"; own fn leak(Inner) returns Inner {}')
    err = invoke(cli, 'check', consumer, accept=False)
    require("linear type 'Inner' is not visible" in err, err)
    consumer.write_text('''use "booking.vlib";
    linear Inner { Local(array); }
    own fn useWidth(Ticket) returns array prove { spare >= input.width; } {
      call contract releaseTicket();
    }''')
    report = invoke(cli, 'check', consumer)
    require('verified spare >= input.width' in report and 'Spare(' not in report, report)

    # A projection path cannot be copied verbatim from either provider.
    wrapper = folder / 'prepare.vlib'
    wrapper.write_text((LIBRARY / wrapper.name).read_text().replace('width + 11', 'width + 13'))
    client = folder / 'client.v'
    client.write_text((LIBRARY / 'booking.v').read_text().replace('width + 16', 'width + 18'))
    reports = []
    for implementation in (ref.read_text(), source):
        candidate.write_text(implementation)
        reports.append(invoke(cli, 'check', wrapper))
        lines = invoke(cli, 'trace', client).splitlines()
        event, _ = trace_event(lines, 'drop a ')
        require('words=[9, 8]' in event, event)
        require(fields(lines[-1])['burned'] == 0, lines[-1])
    require(reports[0] == reports[1] and 'verified amortized' in reports[0], reports)


def public_types(cli, folder):
    old, new = folder / 'old.vlib', folder / 'new.vlib'
    base = '''linear Ticket { Hold(array); }
exits Status { Ok(Ticket); }
exits Reply { Done(Status, array); }
own fn keep(Reply) returns Reply prove {
  progress with 0 free_cells;
  grant <= 1, extra_cells <= 0, frames <= 1;
} {}
'''
    old.write_text(base)
    private = base.replace('Hold(array)', 'Waiting(pending); Clear(array)')
    new.write_text(private)
    compare(cli, old, new, ('keep',))
    for source, error in [
            (private.replace('linear Ticket', 'exits Ticket'), 'visibility'),
            (private.replace('exits Status', 'linear Status'), 'visibility'),
            (private.replace('Ok(', 'Fine('), 'public constructors'),
            (private.replace('Status, array', 'array, Status'), 'public constructors'),
            (private.replace('keep(Reply) returns Reply', 'keep(Status) returns Status'), 'expected input')]:
        new.write_text(source)
        compare(cli, old, new, ('keep',), error)

    # Both names exist in both libraries, and both aliases could be
    # proved. A guarantee about one component cannot silently move.
    bundle = '''linear Pair {
  Both(array, array);
  measure left = spare first;
  measure right = spare second;
}
own fn keep(Pair) returns Pair prove {
  progress with 0 free_cells;
  grant <= 1, extra_cells <= 0, frames <= 1;
  measure left >= input.left;
} {}
'''
    old.write_text(bundle)
    exchanged = bundle.replace('spare first', 'spare X').replace('spare second', 'spare first')
    exchanged = exchanged.replace('spare X', 'spare second')
    new.write_text(exchanged)
    compare(cli, old, new, ('keep',))
    # The wrong name now happens to resolve to the old private path.
    new.write_text(exchanged.replace('left >= input.left', 'right >= input.right'))
    compare(cli, old, new, ('keep',), 'spare or measure')


def paired(cli, folder):
    # The selected calls expose Bundle and PairBooking. Even the name
    # Ticket can disappear from the exports of this implementation.
    ref = LIBRARY / 'paired-booking.vlib'
    other = folder / ref.name
    (folder / 'booking.vlib').write_text(EARLY.read_text())
    source = ref.read_text().replace('export Ticket, Bundle', 'export Bundle')
    other.write_text(source)
    names = ('bookPair', 'openPair')
    compare(cli, ref, other, names)
    compare(cli, other, ref, names)
    other.write_text(source.replace('spare second >= input.index;', ''))
    compare(cli, ref, other, names, 'spare or measure')


if __name__ == '__main__':
    cli = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v'
    with TemporaryDirectory() as tmp:
        for test in (controls, nested, public_types, paired):
            test(cli, Path(tmp))
    print('Opaque ownership contracts and representation changes passed.')
