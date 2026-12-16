#!/usr/bin/env -S python3 -B
"""Check ownership calls that use only a provider's published contract."""

import argparse
from pathlib import Path
import shutil
import tempfile

from loan import check_array, fixture, reject
from selection_baseline import fields, trace_event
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


def check_amortized(cli, folder):
    reference = LIBRARY / 'batch.vlib'
    direct = reference.read_text()
    ticket = (LIBRARY / 'batch-ticket.vlib').read_text()
    batches = LIBRARY / 'portable-batches.vlib'
    proof = invoke(cli, 'check', batches)
    require('grant at_most capacity + 24*width + 55 extra_cells at_most 2*capacity + 24*width' in proof
            and 'verified amortized steps <= 24*width + 55, slots <= 8*width' in proof, proof)
    provider = folder / reference.name
    wrapper = folder / batches.name
    shutil.copyfile(batches, wrapper)
    pool = batches.with_suffix('.v').read_text()
    client = folder / 'batches.v'
    # Every success pays an extra wrap and match with the second provider.
    # The public wrapper, final data and immediate refund stay the same.
    for source, overhead in [(direct, 0), (ticket, 2)]:
        provider.write_text(source)
        invoke(cli, 'check', provider, '--against', reference, 'batch')
        invoke(cli, 'check', wrapper, '--against', batches, 'eightBatches')
        require(invoke(cli, 'check', wrapper) == proof, source)
        for cells, successes, need, spent, capacity in [
                (2, 0, 41, 39, 1), (5, 1, 46, 42, 3), (15, 2, 53, 47, 6),
                (19, 5, 70, 58, 12), (37, 8, 75, 75, 24)]:
            client.write_text(pool.replace('cells 15', f'cells {cells}'))
            lines = invoke(cli, 'trace', client).splitlines()
            event, _ = trace_event(lines, 'call eightBatches')
            extra = successes * overhead
            require(fields(event) == dict(need=need+extra, spent=spent+extra,
                                          returned=need-spent, held=0), event)
            check_array(lines, 'drop a ', [41] + [7]*(2*successes), capacity)
            require(need + extra <= 1 + 24*2 + 55, event)

    clause = 'amortized steps <= 3*width + 6, slots <= width;'
    for changed in ['', clause.replace('+ 6', '+ 4'), clause.replace('slots <= width', 'slots <= 2*width')]:
        provider.write_text(direct.replace(clause, changed))
        invoke(cli, 'check', provider)
        message = invoke(cli, 'check', provider, '--against', reference, 'batch', accept=False)
        require('different amortized budget' in message, message)
    # Parameter names and the syntactic order of the terms are private.
    provider.write_text(ticket.replace('3*width + 6', '6 + width*3').replace('width', 'n'))
    invoke(cli, 'check', provider, '--against', reference, 'batch')
    require(invoke(cli, 'check', wrapper) == proof, proof)

    # Spare precision in either field must stay private.
    provider.write_text(direct.replace('slots <= width', 'slots <= 2*width'))
    err = invoke(cli, 'check', wrapper, accept=False)
    require('cannot prove amortized' in err and 'slots <= 4*width' in err, err)

    # The direct provider could prove the cheaper price privately. A
    # modular wrapper cannot rely on it until the contract changes.
    provider.write_text(direct)
    wrapper.write_text(batches.read_text().replace('6*width + 13, slots', '6*width + 12, slots'))
    err = invoke(cli, 'check', wrapper, accept=False)
    require('cannot prove amortized' in err and '6*width + 13' in err, err)
    for claim, reason in [
            (clause.replace('+ 6', '+ 5'), 'cannot prove amortized'),
            (clause.replace('slots <= width', 'slots <= 0'), 'cannot prove amortized'),
            (clause.replace('3*width', 'width*width'), 'literal factor'),
            (clause.replace('3*width', 'capacity'), 'cannot depend on capacity'),
            (clause.replace('slots <= width', 'slots <= capacity'), 'cannot depend on capacity'),
            (clause.replace('+ 6', f'+ {2**4096}'), '4096-bit coefficient limit'),
            (clause * 2, "duplicate 'amortized'"),
            ('on ready ' + clause, 'exit prefix'),
            ('when width == 0 ' + clause, 'unconditional'),
            (clause.replace(', slots <= width', ''), "expected ','")]:
        provider.write_text(ticket.replace(clause, claim))
        err = invoke(cli, 'check', provider, accept=False)
        require(reason in err, err)


def check_amortized_arguments(cli, folder):
    # Pass distinct arguments through sibling owners, then through a local
    # in just one alternative. Both providers must support the same claims.
    source = '''use "batch.vlib";
    own fn both(array, array, word n, word m) returns (array, array)
    prove { amortized steps <= 3*n + 3*m + 15, slots <= n + m; } {
      first { call contract batch(m); }
      second { call contract batch(n); }
    }
    own fn alternate(array, word n, word m) returns array
    prove { amortized steps <= 3*n + 3*m + 10, slots <= n + m; } {
      word w = m;
      if n { call contract batch(w); } else { call contract batch(n); }
    }'''
    client = folder / 'mixed.vlib'
    for name in ('batch.vlib', 'batch-ticket.vlib'):
        shutil.copyfile(LIBRARY / name, folder / 'batch.vlib')
        client.write_text(source)
        report = invoke(cli, 'check', client)
        require(report.count('uses contract batch') == 2, report)
        # The pair now needs two copies of n.
        client.write_text(source.replace('batch(m)', 'batch(n)'))
        err = invoke(cli, 'check', client, accept=False)
        require('slots <= 2*n' in err, err)
        # Either arm uses n, so m can be removed from the join.
        tight = source.replace('3*n + 3*m + 10, slots <= n + m', '3*n + 10, slots <= n')
        client.write_text(tight)
        err = invoke(cli, 'check', client, accept=False)
        require('cannot prove amortized' in err and 'slots <= n + m' in err, err)
        client.write_text(tight.replace('batch(w)', 'batch(n)'))
        invoke(cli, 'check', client)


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
        check_amortized(cli, folder)
        check_amortized_arguments(cli, folder)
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
