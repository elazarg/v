"""Measure the contribution of public residual caps in the intake replay."""

import argparse
import json
from math import prod
from pathlib import Path
import tempfile

from modular import DIRECT, HERE, LIBRARY, REFINEMENT, cases, evaluate, verify
from harness import install, run

NET_DEBIT = 'net_debit <= 10'
GROWTH = 'growth <= capacity + width'
VERSIONS = {
    'refined': (),
    'net_debit': (NET_DEBIT,),
    'growth': (GROWTH,),
    'both': (NET_DEBIT, GROWTH),
}
EXAMPLE = dict(capacity=8, target=5, minimum=3, actual=5)


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f'expected one occurrence of {old!r}')
    return source.replace(old, new)


def provider_source(implementation, fields):
    lines = [REFINEMENT]
    if NET_DEBIT in fields:
        lines[0] = REFINEMENT.removesuffix(';') + f', {NET_DEBIT};'
    if GROWTH in fields:
        lines.append(f'on Ready {GROWTH};')
    marker = '  on Ready spare first >= width;'
    return replace_once(implementation, marker, '\n'.join(['  ' + line for line in lines] + [marker]))


def checked_provider(cli, folder, name, fields):
    with tempfile.TemporaryDirectory() as tmp:
        installed = Path(tmp)
        install(installed, name, folder)
        summary = run(cli, installed, 'check', 'client.vlib')
        if sum(line.strip() == 'uses contract prepareCapture' for line in summary) != 3:
            raise ValueError(f'{name}: client did not check all three modular callers')
        if any(line.strip() == 'uses linked prepareCapture' for line in summary):
            raise ValueError(f'{name}: provider call remained linked')
        checked = {}
        for label in ('Full', 'Ready'):
            verified = f'on CaptureSpace.{label} verified '
            checked[label] = {item for line in summary if line.strip().startswith(verified)
                              for item in line.strip().removeprefix(verified).split(', ')}
        full_caps = REFINEMENT.removeprefix('on Full ').removesuffix(';').split(', ')
        if not set(full_caps) <= checked['Full']:
            raise ValueError((name, fields, checked))
        for label, field in [('Full', NET_DEBIT), ('Ready', GROWTH)]:
            if (field in checked[label]) != (field in fields):
                raise ValueError((name, fields, checked))


def bounds(contract):
    _, grant = contract.split(' grant at_most ', 1)
    grant, extra = grant.split(' extra_cells at_most ', 1)
    extra, frames = extra.split(' frames ', 1)
    return dict(grant=grant, extra_cells=extra, frames=int(frames))


def alternatives(formula):
    return (formula.removeprefix('max(').removesuffix(')').split(', ')
            if formula.startswith('max(') else [formula])


def canonical(formulas):
    return {metric: sorted(alternatives(formula)) if isinstance(formula, str) else formula
            for metric, formula in formulas.items()}


def sample(formula):
    if isinstance(formula, int):
        return formula
    return max(sum(prod(int(f) if f.isdecimal() else EXAMPLE[f] for f in term.split('*'))
                   for term in expression.split(' + ')) for expression in alternatives(formula))


def example_reduction(before, after):
    return {metric: sample(before[metric]) - sample(after[metric]) for metric in before}


def compare(cli):
    for file in ('task.sha256', 'protocol.sha256', 'scorer.sha256', 'submission.sha256'):
        verify(file)
    fixtures = cases()
    prefixes = sum(len(case['calls']) for case in fixtures)
    linked = json.loads((HERE / 'results.json').read_text())
    source = (HERE / 'client.vlib').read_text()
    call = 'call prepareCapture('
    count = source.count(call)
    if count != 5:
        raise ValueError(f'expected five provider calls, found {count}')
    client = replace_once(source, 'use "space.vlib";', 'use "refined.vlib";')
    client = client.replace(call, 'call contract prepareCapture(')
    implementations = {'direct': DIRECT, 'tickets': (LIBRARY / 'variable-retry.vlib').read_text()}
    entries = ('stageBatch', 'finishBatch')
    report = {'provider_calls': count, 'prefixes': prefixes, 'full_refinement': REFINEMENT,
              'example_inputs': EXAMPLE, 'versions': {}}
    for version, fields in VERSIONS.items():
        receipts = {}
        for name, implementation in implementations.items():
            with tempfile.TemporaryDirectory() as tmp:
                folder = Path(tmp)
                (folder / 'client.vlib').write_text(client)
                (folder / 'refined.vlib').write_text(provider_source(implementation, fields))
                checked_provider(cli, folder, name, fields)
                result = evaluate(cli, name, fixtures, folder)
            if result.get('all_observations') != len(fixtures):
                raise ValueError((name, version, result))
            if result['cases'] != linked[name]['frozen']['cases']:
                raise ValueError(f'{name}: {version} changed observations or receipts')
            receipts[name] = sum(len(case['calls']) for case in result['cases'])
            if receipts[name] != prefixes:
                raise ValueError((name, version, receipts[name], prefixes))
            formulas = {entry: bounds(next(line for line in result['contracts']
                                           if line.startswith(f'own {entry}('))) for entry in entries}
            if name == 'direct':
                version_formulas = formulas
            elif any(canonical(formulas[entry]) != canonical(version_formulas[entry]) for entry in entries):
                raise ValueError(f'{version}: provider substitution changed client bounds')
        report['versions'][version] = dict(caps=fields, bounds=version_formulas, identical_receipts=receipts)

    refined = report['versions']['refined']['bounds']
    historical = json.loads((HERE / 'modular.json').read_text())['refined']
    if [canonical(refined[entry]) for entry in entries] != [canonical(bounds(line)) for line in historical]:
        raise ValueError('refined bounds differ from the previous modular replay')
    for version, row in report['versions'].items():
        if version != 'refined':
            row['example_reduction_from_refined'] = {
                entry: example_reduction(refined[entry], row['bounds'][entry]) for entry in entries
            }
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    print(json.dumps(compare(parser.parse_args().cli.resolve()), indent=2, sort_keys=True))
