#!/usr/bin/env -S python3 -B
"""Check the two-buffer partition and its published ownership contract."""

import argparse
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from bounded import WORD_MAX
from checked_index import fixture
from duplex import array_drop, reject
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


IMPORT = 'use "split-runs.vlib";'
CONTRACT = IMPORT + '''
own fn viaContract(array, array) returns (array, array) {
  call contract splitRuns();
}
'''


def capacity(words):
    return 1 << (len(words) - 1).bit_length() if words else 0


def setup(low, high):
    lines = []
    for name, words in (('low', low), ('high', high)):
        lines.append(f'array {name};')
        lines.extend(f'push {name} {word};' for word in words)
    return '\n'.join(lines)


def check_partition(cli, path, low, high, *, contract=False):
    name = 'viaContract' if contract else 'splitRuns'
    prefix = f'call {name}((low, high)) -> (low, high) '
    body = f'{setup(low, high)}\nlet (low, high) = call {name}(low, high); drop low; drop high;'
    low_cap, high_cap = capacity(low), capacity(high)
    occupied = low_cap + high_cap + 2
    # Incremental seeding can briefly hold both blocks during a capacity increase.
    cells = max(low_cap + low_cap // 2 + 1, occupied + high_cap // 2)
    fixture(path, CONTRACT if contract else IMPORT, body, cells=cells, steps=50000,
            frames=3 if contract else 2)
    lines = invoke(cli, 'trace', path).splitlines()
    call, ledger = trace_event(lines, prefix)
    detail, account = fields(call), fields(ledger)
    require(detail['need'] == detail['spent'] + detail['returned'], call)
    require(account['cells'] == account.get('during', occupied) == occupied, ledger)
    require(account['work'] == detail['spent'] and account['held'] == 0, ledger)

    ordered = sorted(low + high)
    for handle, expected, cap in (
        ('low', ordered[:len(low)], low_cap), ('high', ordered[len(low):], high_cap),
    ):
        event, _ = trace_event(lines, f'drop {handle} ')
        actual = array_words(event)
        require(sorted(actual) == expected, f'{low}, {high}: {event}, expected {expected}')
        array_drop(lines, handle, actual, cap)


def check_example(cli):
    library = LIBRARY / 'split-runs.vlib'
    checked = invoke(cli, 'check', library).splitlines()
    require(checked[0].startswith('own splitRuns('), checked)
    require(len(checked) == 3 and 'verified progress with 0 free_cells' in checked[-1], checked)
    require('verified grant <= 23*capacity*capacity + 133*capacity + 66, '
            'extra_cells <= 0, frames <= 2, growth <= 0' in checked[1], checked)
    path = library.with_suffix('.v')
    output = invoke(cli, 'trace', path)
    require(output == path.with_suffix('.out').read_text(), output)
    funding = invoke(cli, 'funding', path)
    require('minimum-initial=831' in funding and 'gate=811' in funding, funding)
    rejected = invoke(cli, 'check', path, '--draw', '830', accept=False)
    require('need 811 free steps, only 810 guaranteed' in rejected, rejected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    check_example(cli)
    with TemporaryDirectory() as directory:
        path = Path(directory) / 'case.v'
        for name in ('split-runs.vlib', 'selection-sort.vlib', 'indexed.vlib'):
            shutil.copyfile(LIBRARY / name, path.with_name(name))
        for low, high in (
            ([], []), ([], [4, 1, 1]), ([8, 7, 2], []),
            ([8, 9, 10, 11], [0]), ([9], [0, 1, 2, 3]),
            ([6, 6, 6], [6, 6]), ([0, 3, 5], [5, 6, 9]),
            ([33, 2, 8, 3, 7], [33, 7, 8, 1]),
            ([WORD_MAX, WORD_MAX, 0], [WORD_MAX, 2, 1]),
        ):
            check_partition(cli, path, low, high)
        check_partition(cli, path, [WORD_MAX], [2], contract=True)
        fixture(path, IMPORT, 'array low; let (low, high) = call splitRuns(low, low);')
        reject(cli, path, "duplicate input owner 'low'")
    print('Two-buffer partition checks passed.')


if __name__ == '__main__':
    main()
