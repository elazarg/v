#!/usr/bin/env -S python3 -B
"""Check ownership calls that use only a provider's published contract."""

import argparse
from pathlib import Path
import shutil
import tempfile

from loan import check_array, fixture, reject
from shortlist import LIBRARY, ROOT, invoke, require
from variable_spare import DIRECT, EXAMPLE, PROVIDER


PORTABLE = LIBRARY / 'portable-retry.v'
GRANT = 'capacity + 2*width + 20'
CAPS = f'grant <= {GRANT}, extra_cells <= 2*capacity + width, frames <= 3'
FULL_FACT = '  on Full implies width > 0;\n'
RECOVERY = 'reserve 1000; match { ready { cancel; } refused {} }'
GUARDED = f'''
      Full {{
        if width == 0 {{ first {{ {RECOVERY} }} }} else {{}}
      }}
'''


def use_contract(source):
    return source.replace('call prepareCapture(', 'call contract prepareCapture(')


def capture_proof(cli, path):
    checked = invoke(cli, 'check', path)
    summary = checked.splitlines()
    index = next(i for i, line in enumerate(summary) if line.startswith('own markMissing('))
    rows = [summary[index]]
    for row in summary[index + 1:]:
        if not row.startswith('  '):
            break
        rows.append(row)
    proof = [rows[0], next(row for row in rows if row.startswith('  all inputs '))]
    require(f'verified {CAPS}' in proof[1], checked)
    require(any('uses contract prepareCapture' in row for row in rows), checked)
    return proof


def compare_trace(cli, path, source, linked):
    path.write_text(source)
    trace = invoke(cli, 'trace', path)
    path.write_text(linked)
    require(trace == invoke(cli, 'trace', path), 'contract and linked traces differ')
    return trace


def delivery_example(cli):
    trace = invoke(cli, 'trace', PORTABLE)
    require(trace == PORTABLE.with_suffix('.out').read_text(), 'portable-retry trace changed')
    checked = invoke(cli, 'check', PORTABLE)
    require('verified grant <= capacity + 9, extra_cells <= 2*capacity + 1, frames <= 2'
            in checked, checked)
    require('on Delivery.Empty verified implies units == 0' in checked, checked)
    require('on Delivery.Scheduled verified implies units > 0' in checked, checked)
    lines = trace.splitlines()
    check_array(lines, 'drop samples ', [41, 255, 255, 255], 4)
    check_array(lines, 'drop reference ', [19], 1)
    check_array(lines, 'drop manifest ', [6], 1)


def check_provider_swaps(cli, client, provider, original, providers):
    modular = use_contract(original)
    portable = PORTABLE.read_text()
    proofs = []
    for name, implementation in providers.items():
        provider.write_text(implementation)
        client.write_text(modular)
        proofs.append(capture_proof(cli, client))
        compare_trace(cli, client, modular, original)
        trace = compare_trace(cli, client, portable, portable.replace('call contract ', 'call '))
        if name == 'tickets':
            require(trace == PORTABLE.with_suffix('.out').read_text(), 'ticket trace changed')

        # The direct implementation's cheaper private price remains available to linked calls.
        tight = original.replace('2*width + 20', '2*width + 19')
        client.write_text(tight)
        if name == 'direct':
            invoke(cli, 'check', client)
        else:
            reject(cli, client, 'grant: cannot prove')
        client.write_text(use_contract(tight))
        reject(cli, client, 'grant: cannot prove')

        guarded = original.replace('Full {}', GUARDED)
        client.write_text(use_contract(guarded))
        reject(cli, client, 'grant: cannot prove')
        provider.write_text(implementation.replace('  on Ready spare', FULL_FACT + '  on Ready spare'))
        compare_trace(cli, client, use_contract(guarded), guarded)

    require(proofs[0] == proofs[1], f'provider swap changed the client proof: {proofs}')
    require(f'grant at_most {GRANT} extra_cells at_most 2*capacity + width frames 3'
            in proofs[0][0], proofs[0])

    provider.write_text(providers['direct'])
    client.write_text(modular.replace('frames <= 3;', 'frames <= 2;'))
    reject(cli, client, 'frames: need 3, cap 2')
    client.write_text(modular.replace('extra_cells <= 2*capacity + width', 'extra_cells <= capacity + width'))
    reject(cli, client, 'extra_cells: cannot prove')


def with_quotient(implementation, numerator):
    head, body = implementation.split('} {\n', 1)
    original = body.strip().removesuffix('}')
    return head + f'''}} {{
      word x = {numerator} / 2;
      if x == 0 {{
        {original}
      }} else {{
        reorder (reference, samples) to (samples, reference);
        wrap CaptureSpace.Full;
      }}
    }}
'''


def check_equal_receipts_control(cli, client, provider, original):
    guarded = original.replace('Full {}', GUARDED)
    unchecked = guarded.replace(f'prove {{ {CAPS}; }}', '')
    observations = []
    for numerator in (0, 1):
        provider.write_text(with_quotient(DIRECT, numerator))
        client.write_text(original)
        checked = invoke(cli, 'check', client)
        trace = invoke(cli, 'trace', client)
        client.write_text(guarded)
        if numerator == 0:
            invoke(cli, 'check', client)
        else:
            reject(cli, client, 'grant: cannot prove')
        client.write_text(use_contract(guarded))
        reject(cli, client, 'grant: cannot prove')
        client.write_text(unchecked)
        observations.append((checked, trace, invoke(cli, 'trace', client)))
    require(observations[0] == observations[1], 'quotient control changed linked receipts')


def check_missing_caps(cli, client, provider, original):
    diagnostic = 'call contract prepareCapture requires unconditional grant, extra_cells and frames'
    for term in (
        'grant <= capacity + width + 14, ',
        'extra_cells <= 2*capacity + width, ',
        ', frames <= 2',
    ):
        provider.write_text(DIRECT.replace(term, ''))
        client.write_text(original)
        invoke(cli, 'check', client)
        client.write_text(use_contract(original))
        reject(cli, client, diagnostic)

    # A verified condition supplies a cap only for that input, even at a literal call.
    provider.write_text(DIRECT.replace('grant <=', 'when width == 0 grant <='))
    linked = original.replace('prepareCapture(width)', 'prepareCapture(0)')
    client.write_text(linked)
    invoke(cli, 'check', client)
    client.write_text(use_contract(linked))
    reject(cli, client, diagnostic)


def check_claims(cli, client, provider, original):
    client.write_text(use_contract(original.replace('Full {}', GUARDED)))
    for exit_name in ('Ready', 'Full'):
        claim = f'  on {exit_name} implies width == 0;\n'
        provider.write_text(DIRECT.replace('  on Ready spare', claim + '  on Ready spare'))
        reject(cli, client, f'cannot prove word condition on exit {exit_name}')
    provider.write_text(DIRECT.replace('exits CaptureSpace', 'linear CaptureSpace')
                        .replace('  on Ready spare first >= width;\n', FULL_FACT))
    reject(cli, client, 'not a public exit')

    provider.write_text(DIRECT.replace('spare first >= width', 'spare first >= 0'))
    client.write_text(use_contract(original))
    reject(cli, client, 'grant: cannot prove')


def check_claim_operands(cli, client, delivery):
    implementation = delivery.read_text()
    source = PORTABLE.read_text()
    # The provider's second word argument is the caller's only word argument.
    remapped = implementation.replace('word units)', 'word unused, word units)')
    portable = source.replace('planDelivery(units)', 'planDelivery(0, units)')
    delivery.write_text(remapped)
    client.write_text(portable)
    invoke(cli, 'check', client)
    client.write_text(portable.replace('planDelivery(0, units)', 'planDelivery(units, 0)'))
    # Zero is a valid literal, so the Empty arm must still reject a positive caller input.
    reject(cli, client, 'grant: cannot prove')

    delivery.write_text(implementation.replace('  on Empty implies units == 0;\n', ''))
    client.write_text(source)
    reject(cli, client, 'grant: cannot prove')
    client.write_text(source.replace('call contract ', 'call '))
    invoke(cli, 'check', client)


def check_exit_budgets(cli, client):
    # Only Empty is reachable at zero. No path-specific estimate from the
    # implementation is visible, including the depth of the unused arm.
    delivery = (LIBRARY / 'portable-retry.vlib').read_text()
    delivery = delivery.replace('grant <= 3, extra_cells <= 0, frames <= 1;',
                                'grant <= 8, extra_cells <= 5, frames <= 4;')
    cap = 'on Empty grant <= 3, extra_cells <= 0, frames <= 1;'
    provider = delivery.replace('on Empty implies', cap + '\n  on Empty implies')
    caller = """
    own fn submit(array, word count) returns Delivery
    prove {
      when count == 0 grant <= 4, extra_cells <= 0, frames <= 2;
    } {
      call contract planDelivery(count);
    }
    """
    fixture(client, provider + caller)
    checked = invoke(cli, 'check', client)
    require('on Delivery.Empty verified grant <= 3, extra_cells <= 0, frames <= 1' in checked,
            checked)
    for missing, why in (('grant <= 3, ', 'grant: cannot prove'),
                         ('extra_cells <= 0, ', 'extra_cells: cannot prove'),
                         (', frames <= 1', 'frames: need 5')):
        fixture(client, provider.replace(missing, '') + caller)
        reject(cli, client, why)
    fixture(client, provider.replace('on Empty grant', 'on Scheduled grant') + caller)
    reject(cli, client, 'grant: cannot prove')
    fixture(client, provider.replace(cap, cap + cap))
    reject(cli, client, 'duplicate budget')
    fixture(client, provider.replace(cap, 'on Empty grant <= 2;'))
    reject(cli, client, 'grant: cannot prove')
    fixture(client, provider.replace(cap, 'on Unknown frames <= 1;'))
    reject(cli, client, 'unknown exit')


def check_shapes(cli, client):
    # The supplier happens to take the first exit every time. Its caller
    # cannot discard the second exit without a public reason.
    source = """
    exits Status { Idle(array); Busy(array); }
    own fn status(array) returns Status
    prove { grant <= 2, extra_cells <= 0, frames <= 1; } {
      wrap Status.Idle;
    }
    own fn inspect(array) returns array
    prove { extra_cells <= 0; } {
      call status();
      match {
        Idle {}
        Busy { reserve 1; match { ready { cancel; } refused {} } }
      }
    }
    """
    for form in ('exits', 'linear'):
        linked = source.replace('exits Status', form + ' Status')
        fixture(client, linked)
        invoke(cli, 'check', client)
        fixture(client, linked.replace('call status', 'call contract status'))
        reject(cli, client, 'extra_cells: cannot prove')
    fixture(client, source.replace('frames <= 1;', 'frames <= 1; on Busy frames <= 1;'))
    reject(cli, client, 'budget requires a reachable exit')

    # A linked local helper discharges a modular caller's nested,
    # parameterized spare guarantee.
    nested = """
    own fn release(array, word count) returns patch {
      trim count;
    }
    exits Space { Room(array, (array, array)); Short(array, (array, array)); }
    own fn retract(array, (array, array), word count) returns Space
    prove {
      grant <= count + 12, extra_cells <= 0, frames <= 2;
      on Room spare second.first >= count;
    } {
      second { first { call release(count); } }
      reorder (p, (a, b)) to (a, (p, b));
      match first {
        ok {
          reorder (a, (p, b)) to (p, (a, b));
          wrap Space.Room;
        }
        short {
          reorder (a, (p, b)) to (p, (a, b));
          wrap Space.Short;
        }
      }
    }
    own fn identity(array) returns array {}
    own fn replace(array, (array, array), word n) returns (array, (array, array))
    prove { extra_cells <= 0; } {
      first { call identity(); }
      call contract retract(n);
      match {
        Room { second { first { reserve n; match { ready { fill 0; } refused {} } } } }
        Short {}
      }
    }
    """
    fixture(client, nested)
    checked = invoke(cli, 'check', client)
    require('uses linked identity' in checked and 'uses contract retract' in checked, checked)
    fixture(client, nested.replace('first { reserve n;', 'second { reserve n;'))
    reject(cli, client, 'extra_cells: cannot prove')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    delivery_example(cli)
    original = EXAMPLE.read_text().replace(
        f'grant <= {GRANT}, extra_cells <= 2*capacity + width', CAPS)
    providers = {'tickets': (LIBRARY / PROVIDER).read_text(), 'direct': DIRECT}
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for name in ('tickets.vlib', 'portable-retry.vlib'):
            shutil.copyfile(LIBRARY / name, folder / name)
        client = folder / PORTABLE.name
        provider = folder / PROVIDER
        check_shapes(cli, client)
        check_exit_budgets(cli, client)
        check_provider_swaps(cli, client, provider, original, providers)
        check_equal_receipts_control(cli, client, provider, original)
        check_missing_caps(cli, client, provider, original)
        check_claims(cli, client, provider, original)
        provider.write_text(providers['tickets'])
        check_claim_operands(cli, client, folder / 'portable-retry.vlib')
    print('Modular ownership contract checks passed.')


if __name__ == '__main__':
    main()
