#!/usr/bin/env -S python3 -B
"""Check library export visibility through the CLI."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from textwrap import dedent

from loan import fixture, reject
from selection_baseline import array_words, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


MODULES = ROOT / 'tests' / 'modules'


def check_error(cli, path, expected, *args):
    diagnostic = invoke(cli, 'check', path, *args, accept=False)
    require(expected in diagnostic, diagnostic)


def check_booking(cli, directory):
    exported = (LIBRARY / 'prepare.vlib').read_text()
    adapter_source = exported.replace('export Room, prepare;', '')
    adapters = []
    for name, source, held in (
        ('pending', LIBRARY / 'booking.vlib', 3),
        ('spare', MODULES / 'provider.vlib', 0),
    ):
        folder = directory / name
        folder.mkdir()
        provider, adapter, client, probe = (folder / file for file in
                                           ('booking.vlib', 'prepare.vlib', 'client.v', 'probe.v'))
        provider.write_text(source.read_text() + 'own fn install(array) returns array {}\n')
        adapter.write_text(adapter_source)
        client.write_text((LIBRARY / 'booking.v').read_text())
        probe_source = (MODULES / 'probe.v').read_text()
        probe.write_text(probe_source)

        check_error(cli, client, 'duplicate ownership function')
        invoke(cli, 'check', probe)

        adapter.write_text(exported)
        adapters.append(adapter)
        summary = invoke(cli, 'check', adapter)
        require('own prepare(' in summary and 'uses contract <private>' in summary, summary)
        for hidden in ('Ticket', 'Attempt', 'order', 'releaseTicket', 'install'):
            require(hidden not in summary, summary)
        invoke(cli, 'check', client)
        trace = invoke(cli, 'trace', client)
        require(trace == (LIBRARY / 'booking.out').read_text(), trace)

        reject(cli, probe, "unknown linear type 'Attempt'")
        only_order = folder / 'order.v'
        fixture(only_order, 'use "prepare.vlib";', 'array a; let result = call order(a, 1);')
        reject(cli, only_order, "unknown ownership function 'order'")

        # A direct import of the provider still makes its ports available.
        probe.write_text(probe_source.replace('use "prepare.vlib";',
                                             'use "prepare.vlib"; use "booking.vlib";'))
        trace = invoke(cli, 'trace', probe)
        _, ledger = trace_event(trace.splitlines(), 'call order(')
        require(f'held={held}' in ledger, trace)

        sibling = folder / 'sibling.vlib'
        sibling.write_text(dedent('''\
            use "prepare.vlib";
            own fn split(array) returns array {
              call order(1);
              match { Ready { call releaseTicket(); } Refused {} }
            }
            '''))
        root = folder / 'root.vlib'
        root.write_text('use "booking.vlib"; use "sibling.vlib";\n')
        check_error(cli, root, "ownership function 'order' is not visible in this library")

    reference, candidate = adapters
    summary = invoke(cli, 'check', candidate, '--against', reference, 'prepare')
    require('verified prepare against reference contract' in summary, summary)
    check_error(cli, candidate, "reference has no owning function, word function or capped stream 'order'",
                '--against', reference, 'order')


def write_painters(directory):
    for side, change in (('Left', 1), ('Right', 10)):
        name = side.lower()
        # Both façades reach private names with different definitions and effects.
        (directory / f'{name}-core.vlib').write_text(dedent(f'''\
            linear State {{ {side}(array); }}
            fn adjust(mut array a) steps infer {{
              for x in a {{ set x = x + {change}; }}
            }}
            own fn close(State) returns array {{ match {{ {side} {{ borrow adjust(); }} }} }}
            own fn paint(array) returns array {{ wrap State.{side}; call close(); }}
            '''))
        (directory / f'{name}.vlib').write_text(dedent(f'''\
            use "{name}-core.vlib";
            export adjust{side}, paint{side};
            fn adjust{side}(mut array a) steps infer {{ call adjust(a); }}
            own fn paint{side}(array) returns array {{ call paint(); }}
            '''))


def check_painters(cli, directory):
    write_painters(directory)
    (directory / 'both.vlib').write_text('use "left.vlib"; use "right.vlib";\n')
    imports = 'use "both.vlib"; use "left.vlib";'
    client = directory / 'paint.v'
    declarations = '''
      fn adjust(mut array a) steps infer { for x in a { set x = x + 100; } }
      own fn paint(array) returns array { borrow adjust(); }
    '''
    body = '''
      array left; push left 7;
      call adjustLeft(left);
      let left = call paintLeft(left);
      array right; push right 7;
      call adjustRight(right);
      let right = call paintRight(right);
      array direct; push direct 7;
      call adjust(direct);
      let direct = call paint(direct);
      drop left; drop right; drop direct;
    '''
    for extra, value in ((declarations, 207), ('use "left-core.vlib";', 9)):
        fixture(client, imports + '\n' + extra, body, frames=4)
        invoke(cli, 'check', client)
        lines = invoke(cli, 'trace', client).splitlines()
        for name, expected in (('left', 9), ('right', 27), ('direct', value)):
            event, _ = trace_event(lines, f'drop {name} ')
            require(array_words(event) == [expected], event)

    fixture(client, imports, 'array a; call adjust(a); drop a;')
    reject(cli, client, "unknown array function 'adjust'")
    fixture(client, imports, 'array a; let a = call paint(a); drop a;')
    reject(cli, client, "unknown ownership function 'paint'")
    fixture(client, imports + ' own fn keep(State) returns State {}')
    reject(cli, client, "unknown linear type 'State'")

    fixture(client, 'use "left-core.vlib"; use "right-core.vlib";')
    check_error(cli, client, 'duplicate')

    # Imported public declarations can be selected for re-export.
    alias = directory / 'alias.vlib'
    alias.write_text('use "left.vlib"; export adjustLeft;\n')
    fixture(client, 'use "alias.vlib";', 'array a; push a 7; call adjustLeft(a); drop a;')
    trace = invoke(cli, 'trace', client)
    event, _ = trace_event(trace.splitlines(), 'drop a ')
    require(array_words(event) == [8], event)
    fixture(client, 'use "alias.vlib";', 'array a; let a = call paintLeft(a); drop a;')
    reject(cli, client, "unknown ownership function 'paintLeft'")

    interface = directory / 'left.vlib'
    invoke(cli, 'price', interface, 'adjustLeft', 'direct')
    invoke(cli, 'quote', interface, 'adjustLeft', 'direct', '1', '1')
    for command, args in (('price', ()), ('quote', ('1', '1'))):
        for target in ('adjust', '#0.adjust'):
            diagnostic = invoke(cli, command, interface, target, 'direct', *args, accept=False)
            require('unknown' in diagnostic and target in diagnostic, diagnostic)


def check_stream(cli, directory):
    # The public capped alias depends on a hidden stream. Its private
    # caller still handles both the initial refusal and the retry.
    name = 'contract-log.vlib'
    interface = directory / name
    first, rest = (LIBRARY / name).read_text().split('\n', 1)
    interface.write_text(f'{first}\nexport ContractLog, recordBatch, appendLog;\n{rest}')
    (directory / 'telemetry.vlib').write_text((LIBRARY / 'telemetry.vlib').read_text())
    client = directory / 'contract-log.v'
    client.write_text((LIBRARY / client.name).read_text())
    invoke(cli, 'check', interface, '--against', LIBRARY / name, 'appendLog')
    summary = invoke(cli, 'check', interface)
    require('appendLog(' in summary and 'record_samples' not in summary and '#' not in summary, summary)
    trace = invoke(cli, 'trace', client)
    require(trace == (LIBRARY / 'contract-log.out').read_text(), trace)


def check_interfaces(cli, directory):
    path = directory / 'interface.vlib'
    private_type = 'linear Hidden { Hold(array); }\n'
    declarations = private_type + dedent('''\
        exits Inner { Done(array, Hidden); }
        exits Outer { Done(Inner); }
        own fn openHidden(array) returns Hidden { wrap Hidden.Hold; }
        own fn closeHidden(Hidden) returns array { match { Hold {} } }
        ''')
    for exported in ('openHidden', 'closeHidden', 'Inner', 'Outer, Inner'):
        path.write_text(f'export {exported};\n' + declarations)
        check_error(cli, path, "private type 'Hidden'")
        path.write_text(f'export {exported}, Hidden;\n' + declarations)
        invoke(cli, 'check', path)

    for exported, diagnostic in (
        ('missing', "unknown export 'missing'"),
        ('Hidden, Hidden', "duplicate export 'Hidden'"),
    ):
        path.write_text(f'export {exported};\n' + private_type)
        check_error(cli, path, diagnostic)


    public = 'own fn keep(array) returns array {}'
    for text, diagnostic in (
        (public + ' export keep;', "place one 'export'"),
        ('export keep; export keep; ' + public, "place one 'export'"),
        ('export keep; linear keep { K(array); } ' + public, "ambiguous export 'keep'"),
        ('export keep; linear array { K(array); } ' + public, "duplicate linear type 'array'"),
        ('export keep; ' + public + ' fn bad(mut array a) steps at_most 0 { return; }',
         'cannot prove'),
        ('export keep; ' + public + ' own fn bad(array) returns array { call missing(); }',
         "ownership function 'missing' is not visible"),
    ):
        path.write_text(text)
        check_error(cli, path, diagnostic)
    pool = directory / 'exports.v'
    fixture(pool, 'export keep; ' + public)
    check_error(cli, pool, "'export' requires a .vlib")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with TemporaryDirectory() as temporary:
        directory = Path(temporary)
        check_booking(cli, directory)
        check_painters(cli, directory)
        check_interfaces(cli, directory)
        check_stream(cli, directory)
    print('Library export checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
