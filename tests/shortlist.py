#!/usr/bin/env -S python3 -B
"""Check a resource contract against two interchangeable selector libraries."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from selection_baseline import array_words, fields


ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / 'examples' / 'library'
PROVIDERS = ('heap.vlib', 'selection.vlib')
MODES = ('direct', 'inline', 'direct-all', 'inline-all')
GRANT = 77 * 4 * 4 + 113 * 4 + 7
COMMON_BOUND = '77*n*n + 113*n + 7'
HEAP_BOUND = '77*n*bits(n) + 36*n + 7'


def invoke(cli, command, *args, accept=True):
    result = subprocess.run([cli, command, *args], capture_output=True, text=True, timeout=20)
    if accept and not result.returncode and not result.stderr:
        return result.stdout
    if not accept and result.returncode and result.stderr and not result.stdout:
        return result.stderr
    expected = 'successful output' if accept else 'an error with no output'
    raise ValueError(f'{command} {args}: expected {expected}, exited {result.returncode}\n'
                     f'{result.stdout}{result.stderr}')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_client(cli, client):
    summary, = [line for line in invoke(cli, 'check', client).splitlines()
                if line.startswith('pool ')]
    require(summary == 'pool work<=3408 host=0 free>=0 burned=0 peak cells=8 slots=0 frames=3',
            f'unexpected pool summary: {summary}')

    lines = invoke(cli, 'trace', client).splitlines()
    calls = [line.split(' | ', 1) for line in lines if line.startswith('call ')]
    expected = [('smallest(cheapest, samples, 2)', 'full', []),
                ('smallest(cheapest, samples, 2)', 'ok', [2, 4]),
                ('largest(best, samples, 2)', 'ok', [8, 8])]
    require(len(calls) == len(expected), f'unexpected selector calls: {calls}')
    refunds = []
    for (event, ledger), (signature, status, words) in zip(calls, expected):
        detail = fields(event)
        spent, refunded = detail['spent'], detail['returned']
        require(event.startswith(f'call {signature} -> {status} '), event)
        require(array_words(event) == words and detail['capacity'] == len(words), event)
        require(detail['reserved'] == GRANT and spent + refunded == GRANT, event)
        require(fields(ledger)['work'] == spent + 1 and fields(ledger)['cells'] == 8, ledger)
        if status == 'full':
            require(spent == 3, event)
        else:
            require(refunded > 0, event)
            refunds.append(refunded)

    source, = [line for line in lines if line.startswith('drop samples ')]
    require(array_words(source) == [8, 2, 8, 4], source)
    require(fields(lines[-1])['free'] == sum(refunds), lines[-1])
    return summary, tuple(refunds)


def check_quotes(cli, interface):
    for name in ('smallest', 'largest'):
        for mode in MODES:
            # The public quote uses total entry length and the published frames.
            # Even a known zero limit does not expose the provider's early exit.
            for sizes in (('0', '0', '4'), ('1', '2', '3')):
                quote = invoke(cli, 'quote', interface, name, mode, *sizes, '--words', '0')
                require(fields(quote) == {'reserved': GRANT, 'frames': 3, 'ceiling': GRANT}, quote)


def contract_summary(cli, interface):
    summary = tuple(line for line in invoke(cli, 'check', interface).splitlines()
                    if line.startswith(('smallest(', 'largest(')))
    require(len(summary) == 2, f'expected both selector summaries, got {summary}')
    require(all('preallocate once on full unchanged steps at_most 3' in line for line in summary),
            'missing refusal guarantees')
    return summary


def check_client_limits(cli, client, source, contract):
    padded = client.with_name('padded-refusal.vlib')
    padded.write_text(contract.replace('on full steps at_most 3', 'on full steps at_most 4'))
    invoke(cli, 'check', padded)
    variants = {
        'one-step-short': source.replace('draw 1712;', 'draw 1711;'),
        'too-few-frames': source.replace('frames 3', 'frames 2'),
        'spend-refund': source.replace('  drop samples;', '  drop samples;\n  burn 1;'),
        'overstated-retry-credit': source.replace('shortlist.vlib', padded.name),
    }
    for name, mutated in variants.items():
        require(mutated != source, f'{name}: client fixture changed')
        path = client.with_name(name + '.v')
        path.write_text(mutated)
        for command in ('check', 'trace'):
            invoke(cli, command, path, accept=False)


def check_implementations(cli, interface, contract, provider):
    variants = {
        'low-refusal-limit': contract.replace('on full steps at_most 3', 'on full steps at_most 2'),
        'zero-frames': contract.replace('frames 3', 'frames 0'),
        'no-budget': contract.replace('steps at_most ' + COMMON_BOUND, 'steps infer'),
        'wrong-return': contract.replace('word k)', 'word k) returns word'),
        'missing-limit': contract.replace('append capped k', 'append capped values'),
        'duplicate-names': contract.replace('array values', 'array dst'),
        'wrong-growth': contract.replace('= nsmallest;', '= take_first;'),
        'low-frame-limit': contract.replace('frames 3', 'frames 2'),
        'logarithmic': contract.replace(COMMON_BOUND, HEAP_BOUND),
    }
    for name, mutated in variants.items():
        require(mutated != contract, f'{name}: contract fixture changed')
        path = interface.with_name(name + '.vlib')
        path.write_text(mutated)
        invoke(cli, 'check', path, accept=name == 'logarithmic' and provider == 'heap.vlib')


def reject_invisible_target(cli, folder, contract):
    hidden = folder / 'unresolved.vlib'
    hidden.write_text(contract.replace('use "heap.vlib";\n', ''))
    siblings = folder / 'siblings.vlib'
    siblings.write_text('use "heap.vlib";\nuse "unresolved.vlib";\n')
    invoke(cli, 'check', siblings, accept=False)


def check_alternate_prices(cli, folder):
    # All visits turns the stop estimate quadratic. Inlining finish raises
    # its estimate at n=0. Neither alternative should invalidate the alias
    # or keep auto search from finding a valid price for an unrelated head.
    path = folder / 'alternatives.v'
    path.write_text("""pool steps 0 cells 0 slots 0 frames 0 {
  fn addone(mut array a, word x) steps infer { try reserve a else return; push a x; }
  fn stop(mut array a, word x) steps infer { for y in a { return; } }
  fn head(mut array a) returns word steps infer { for x in a { return x; } return 0; }
  fn finish(mut array a) steps at_most 6*n+1 {
    for y in a { set y = y + 1; return; }
  }
  fn pick(mut array a, array src, word k) steps infer {
    for x in src {
      if len(a) < k { call addone(a, x); } else { call stop(a, x); }
    }
    call finish(a);
  }
  contract fn alias(mut array a, array src, word k)
    steps at_most 14*n+4 frames 2 append capped k on full steps at_most 2 = pick;
}
""")
    for mode in MODES:
        quote = invoke(cli, 'quote', path, 'alias', mode, '1', '1', '1', '--words', '2')
        require(fields(quote) == {'reserved': 32, 'frames': 2, 'ceiling': 32}, quote)
    price = invoke(cli, 'price', path, 'head', 'auto', '3*n+3', '1')
    require('(direct-all)' in price, price)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    source = (LIBRARY / 'shortlist.v').read_text()
    contract = (LIBRARY / 'shortlist.vlib').read_text()

    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name in (*PROVIDERS, 'descent.vlib'):
            shutil.copyfile(LIBRARY / name, folder / name)
        client = folder / 'shortlist.v'
        client.write_text(source)
        interface = folder / 'shortlist.vlib'
        results = []
        contracts = []
        for provider in PROVIDERS:
            bound = contract.replace('use "heap.vlib";', f'use "{provider}";')
            interface.write_text(bound)
            results.append(check_client(cli, client))
            contracts.append(contract_summary(cli, interface))
            check_quotes(cli, interface)
            check_client_limits(cli, client, source, bound)
            check_implementations(cli, interface, bound, provider)

        (heap_summary, heap_refunds), (selection_summary, selection_refunds) = results
        require(heap_summary == selection_summary, 'pool summary changed after switching providers')
        require(contracts[0] == contracts[1], 'contract summaries changed after switching providers')
        require(all(a != b for a, b in zip(heap_refunds, selection_refunds)),
                'expected the two providers to refund different amounts on success')
        reject_invisible_target(cli, folder, contract)
        check_alternate_prices(cli, folder)

    print('Shortlist substitution checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
