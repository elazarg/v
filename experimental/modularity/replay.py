#!/usr/bin/env -S python3 -B
"""Specialize one adapter twice, then compare the boundary actually used."""

from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tests'))
from shortlist import LIBRARY, ROOT, invoke, require


def replay(cli, directory):
    def check(path, *args, error=None):
        result = invoke(cli, 'check', path, *args, accept=error is None)
        if error:
            require(error in result, result)
        return result

    old, new = directory / 'pending', directory / 'spare'
    fixtures = ROOT / 'tests' / 'modules'
    # Recreate the open surface used in the original experiment.
    adapter_text = (LIBRARY / 'prepare.vlib').read_text().replace('export Room, prepare;', '')
    for folder, source in ((old, LIBRARY / 'booking.vlib'), (new, fixtures / 'provider.vlib')):
        folder.mkdir()
        shutil.copyfile(source, folder / 'booking.vlib')
        (folder / 'prepare.vlib').write_text(adapter_text)
        shutil.copyfile(LIBRARY / 'booking.v', folder / 'client.v')
        shutil.copyfile(fixtures / 'probe.v', folder / 'probe.v')
        shutil.copyfile(HERE / 'funding.v', folder / 'funding.v')

    provider, adapter = new / 'booking.vlib', new / 'prepare.vlib'
    compare = ('--against', old / 'prepare.vlib', 'prepare')
    require(check(provider) == check(old / 'booking.vlib'), 'provider summaries differ')
    for name in ('order', 'releaseTicket'):
        check(provider, '--against', old / 'booking.vlib', name,
              error="changed constructors or payloads for 'Ticket'")
    print('Identical summaries. Exact replacement rejected for both Ticket operations.')
    print(check(provider, '--against', old / 'booking.vlib', '--opaque', 'order', 'releaseTicket').strip())
    print(check(adapter, *compare).strip())
    for folder in old, new:
        checked = check(folder / 'client.v')
        for dep in ('prepare', 'order', 'releaseTicket'):
            require(f'uses contract {dep}' in checked, checked)
        require('progress from linked' not in checked, checked)
        trace = invoke(cli, 'trace', folder / 'client.v')
        require(trace == (LIBRARY / 'booking.out').read_text(), trace)
    print('Both installed 8, refused 7 and spent 34 credits in the example.')

    # The pool can bypass prepare via the adapter's transitive imports.
    for folder, held in ((old, 3), (new, 0)):
        probe = folder / 'probe.v'
        trace = invoke(cli, 'trace', probe)
        order, = (row for row in trace.splitlines() if row.startswith('call order('))
        require(f'held={held} |' in order and 'free=1 work=15' in trace, trace)
        print(folder.name, order)
        probe.write_text(probe.read_text().replace('draw 16', 'draw 15'))
        if held:
            check(probe, error='need 4 free steps, only 3 guaranteed')
        else:
            require('free=0 work=15' in invoke(cli, 'trace', probe), 'tight draw failed')
    print('At 15 credits only the early cancellation funds recover.')

    # Even prepare can have distinct actual needs under its common grant of 20.
    for folder, need in ((old, 19), (new, 14)):
        funding = folder / 'funding.v'
        trace = invoke(cli, 'trace', funding)
        require(f'Room need={need} spent=12' in trace and 'free=5 work=18' in trace, trace)
        funding.write_text(funding.read_text().replace('draw 23', 'draw 21'))
        if folder == old:
            check(funding, error='need 19 free steps, only 18 guaranteed')
        else:
            check(funding)
    print('Funding prepare at 20 works for both. At 18 only the spare version runs.')

    source = provider.read_text()
    for clause, replacement, error in (
        ('Ready', 'Granted', "unexpected match arm 'Ready'"),
        ('on Ready measure width >= width;', '', 'cannot prove spare lower bound'),
        ('spare >= input.width;', '', 'cannot prove spare lower bound'),
        ('progress with 0', 'progress with 1', 'cannot prove progress with 0'),
    ):
        provider.write_text(source.replace(clause, replacement))
        check(provider)
        check(adapter, error=error)
    provider.write_text(source)

    # The order of Room's public tags is part of the compared port.
    original = adapter.read_text()
    adapter.write_text(original.replace('Reserved(array); Full(array);',
                                        'Full(array); Reserved(array);'))
    check(new / 'client.v')
    check(adapter, *compare, error="changed constructors or payloads for 'Room'")
    adapter.write_text(original)

    extra = new / 'extra.vlib'
    for operation in ('peek(Ticket) returns array { match { Space {} } }',
                      'forge(array) returns Ticket { wrap Ticket.Space; }'):
        extra.write_text(f'use "prepare.vlib";\nown fn {operation}\n')
        check(extra, error="constructors of 'Ticket' are private")

    # This client names width directly. The adapter only composes inequalities.
    extra.write_text('''use "prepare.vlib";
own fn useWidth(Ticket) returns array
prove { spare >= input.width; } { call contract releaseTicket(); }
''')
    check(extra)
    provider.write_text(source.replace('measure width', 'measure extent')
                        .replace('input.width', 'input.extent'))
    check(adapter, *compare)
    check(extra, error="has no measure 'width'")

    provider.write_text(source + 'own fn install(array) returns array {}\n')
    check(adapter, *compare)
    check(new / 'client.v', error='duplicate ownership function')
    print('Public tags, measures, progress, private constructors and import controls passed.')


if __name__ == '__main__':
    cli = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v'
    with TemporaryDirectory() as tmp:
        replay(cli, Path(tmp))
