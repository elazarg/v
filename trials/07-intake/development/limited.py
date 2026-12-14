"""Replay the intake client with a bounded reverse scan for ticket numbering."""

import argparse
import json
from pathlib import Path
import re
import tempfile

from residuals import VERSIONS, provider_source
from replay import HERE, scaling
from harness import fields, install, run
from load import program
from score import CHECKS, cases, evaluate, verify


ORIGINAL = '''  if remaining == 0 { return; }
  for ticket in reverse queue {
    set ticket = (parcel + remaining - 1) % 2147483648;
    set remaining = remaining - 1;
    if remaining == 0 { return; }
  }'''
LIMITED = '''  for ticket in reverse queue limit count {
    set ticket = (parcel + remaining - 1) % 2147483648;
    set remaining = remaining - 1;
  }'''
RECEIPT = ('need', 'spent', 'returned', 'work')
CLEANUP_DRAW = 2


def checked(cli, provider, fixtures, client):
    result = evaluate(cli, provider, fixtures, client)
    if result.get('all_observations') != len(fixtures):
        failed = next((case for case in result.get('cases', [])
                       if any(not all(call.get(key, False) for key in CHECKS)
                              for call in case['calls'])), None)
        raise ValueError((provider, result.get('error'), failed))
    return result


def compare_prefixes(original, limited):
    def effects(row):
        return {field: value for field, value in row.items() if field not in RECEIPT}

    prefixes = 0
    # Each prefix has already passed the same oracle, including owner contents.
    # Compare the concrete capacities, used cells and peak as well.
    for before, after in zip(original['cases'], limited['cases'], strict=True):
        if before['id'] != after['id']:
            raise ValueError((before['id'], after['id']))
        for left, right in zip(before['calls'], after['calls'], strict=True):
            if effects(left) != effects(right):
                raise ValueError((before['id'], left, right))
            prefixes += 1
    return prefixes


def finish_receipts(result):
    return {case['id']: {key: case['calls'][-1][key] for key in RECEIPT}
            for case in result['cases']}


def write_probe(folder, source, steps=10000000):
    (folder / 'probe.v').write_text(source.replace('steps 10000000 ', f'steps {steps + CLEANUP_DRAW} ')
                                   .replace('draw 10000000;', f'draw {steps};'))


def tight_admission(cli, clients, provider, fixtures, receipts):
    report = {}
    with tempfile.TemporaryDirectory() as tmp:
        folders = {name: Path(tmp) / name for name in clients}
        for name, folder in folders.items():
            folder.mkdir()
            install(folder, provider, clients[name])
        for case in fixtures:
            if not case['id'].startswith('five_'):
                continue
            source = program(case, len(case['calls']))
            # Pay for both drops after finish so the first draw tests its grant.
            source = source.replace('  drop primary;', f'  draw {CLEANUP_DRAW};\n  drop primary;')
            minima = {}
            gates = {}
            for name, folder in folders.items():
                write_probe(folder, source)
                [funding] = run(cli, folder, 'funding', 'probe.v')
                match = re.fullmatch(rf'pool work<=\d+ minimum-first-draw=(\d+) later-draws={CLEANUP_DRAW} '
                                     r'releases=0 minimum-host=\d+ limiting-transfer=(\d+) gate=(\d+)', funding)
                if not match:
                    raise ValueError(funding)
                minimum, transfer, gate = map(int, match.groups())
                write_probe(folder, source, minimum)
                trace = run(cli, folder, 'trace', 'probe.v')
                event, ledger = trace[transfer - 1].split(' | ')
                observed = fields(event) | fields(ledger)
                receipt = receipts[name][case['id']]
                if (not event.startswith('call finishBatch(') or gate != receipt['need']
                        or any(observed[key] != receipt[key] for key in RECEIPT)):
                    raise ValueError((name, case['id'], funding, event, ledger))
                minima[name] = minimum
                gates[name] = gate

            bounded = minima['limited']
            rejected = {}
            for name, steps in [('original', bounded), ('limited', bounded - 1)]:
                folder = folders[name]
                write_probe(folder, source, steps)
                available = gates[name] - (minima[name] - steps)
                expected = f"need {gates[name]} free steps, only {available} guaranteed"
                try:
                    run(cli, folder, 'check', 'probe.v')
                except ValueError as error:
                    if expected not in str(error):
                        raise
                else:
                    raise ValueError((provider, name, case['id'], steps, expected))
                rejected[name] = dict(opening_draw=steps, need=gates[name], available=available)
            report[case['id']] = dict(minimum_opening_draw=minima, rejected=rejected)
    return report


def modular_bound(cli, provider, limited):
    """Use exactly the same two extra promises as the earlier provider comparison."""
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        install(folder, provider, limited)
        space = folder / 'space.vlib'
        space.write_text(provider_source(space.read_text(), VERSIONS['both']))
        client = folder / 'client.vlib'
        source = client.read_text()
        if source.count('call prepareCapture(') != 5:
            raise ValueError('unexpected capture call sites')
        client.write_text(source.replace('call prepareCapture(', 'call contract prepareCapture('))
        lines = run(cli, folder, 'check', 'client.vlib')
        if sum(line.strip() == 'uses contract prepareCapture' for line in lines) != 3:
            raise ValueError('missing contract dependency')
        return next(line for line in lines if line.startswith('own finishBatch('))


def replay(cli):
    for file in ('task.sha256', 'protocol.sha256', 'scorer.sha256', 'submission.sha256'):
        verify(file)
    frozen = cases()
    probes = list(scaling())
    prefixes = sum(len(case['calls']) for case in frozen)
    report = dict(cases=len(frozen), prefixes=prefixes, admission_cleanup_draw=CLEANUP_DRAW, providers={})
    source = (HERE / 'client.vlib').read_text()
    if source.count(ORIGINAL) != 1:
        raise ValueError('expected one numbering loop')
    with tempfile.TemporaryDirectory() as tmp:
        limited = Path(tmp)
        (limited / 'client.vlib').write_text(source.replace(ORIGINAL, LIMITED))
        clients = {'original': HERE, 'limited': limited}
        for provider in ('direct', 'tickets'):
            trials = {name: checked(cli, provider, frozen, folder) for name, folder in clients.items()}
            matching = compare_prefixes(trials['original'], trials['limited'])
            if matching != prefixes:
                raise ValueError((provider, matching, prefixes))
            bounds = {name: next(line for line in result['contracts'] if line.startswith('own finishBatch('))
                      for name, result in trials.items()}
            contract = modular_bound(cli, provider, limited)
            if report.setdefault('limited_contract_finish_bound', contract) != contract:
                raise ValueError('different contract bounds under provider substitution')
            results = {name: checked(cli, provider, probes, folder) for name, folder in clients.items()}
            compare_prefixes(results['original'], results['limited'])
            receipts = {name: finish_receipts(result) for name, result in results.items()}
            for name, rows in receipts.items():
                for label in ('clear', 'cleanup', 'one', 'five'):
                    small, large = (rows[f'{label}_{n}'] for n in (17, 1025))
                    if small['spent'] != large['spent'] or (name == 'limited' and small != large):
                        raise ValueError((provider, name, label, small, large))
            report['providers'][provider] = dict(
                matching_prefixes=matching, finish_bounds=bounds, finish_receipts=receipts,
                admission=tight_admission(cli, clients, provider, probes, receipts))
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    print(json.dumps(replay(parser.parse_args().cli.resolve()), indent=2, sort_keys=True))
