#!/usr/bin/env -S python3 -B
"""Compare the single-row distance library with a full Python matrix."""

from random import Random

from library_cases import array_source, cli_path, client_path, push_capacity
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, invoke, require


MAX_WORD = 4294967295
BOUND = '30*n*n + 47*n + 51'


def matrix(text, pattern, substring):
    """Keep both complete dimensions so no in-place update is shared with V."""
    table = [list(range(len(pattern) + 1))]
    for i, a in enumerate(text, 1):
        table.append([0 if substring else i])
        for j, b in enumerate(pattern, 1):
            table[i].append(min(table[i - 1][j] + 1, table[i][j - 1] + 1,
                                table[i - 1][j - 1] + (a != b)))
    return table


def check_case(cli, client, text, pattern, row, *, alias=False):
    mode_words = (0, 1, MAX_WORD)
    pattern_name = 'text' if alias else 'pattern'
    source = ['pool steps 200000 cells 512 slots 0 frames 1 {',
              'use "distance.vlib";', 'draw 200000;',
              *array_source('row', row), *array_source('text', text)]
    if not alias:
        source.extend(array_source('pattern', pattern))
    source.extend(f'call editDistance(row, text, {pattern_name}, {mode});'
                  for mode in mode_words)
    if not alias:
        source.append('drop pattern;')
    source.extend(('drop text;', 'drop row;', '}'))
    client.write_text('\n'.join(source) + '\n')

    lines = invoke(cli, 'trace', client).splitlines()
    n = len(row) + len(text) + len(pattern)
    ceiling = 30 * n * n + 47 * n + 51
    occupied = 2 + push_capacity(len(row)) + push_capacity(len(text))
    if not alias:
        occupied += 1 + push_capacity(len(pattern))
    for mode in mode_words:
        event, ledger = trace_event(lines, f'call editDistance(row, text, {pattern_name}, {mode}) ')
        expected = row
        result = MAX_WORD
        if len(row) > len(pattern):
            table = matrix(text, pattern, mode != 0)
            result = min(line[-1] for line in table) if mode else table[-1][-1]
            expected = table[-1] + row[len(pattern) + 1:]
        detail, resources = fields(event), fields(ledger)
        require('-> ok' in event and detail['result'] == result and
                array_words(event) == expected, event)
        require(detail['length'] == len(row) and detail['capacity'] == push_capacity(len(row)),
                event)
        require(detail['reserved'] == ceiling == detail['spent'] + detail['returned'], event)
        require(resources['work'] == detail['spent'] + 1 and resources['cells'] == occupied and
                resources.get('during', occupied) == occupied and resources['held'] == 0,
                ledger)

    arrays = [('text', text), ('row', expected)]
    if not alias:
        arrays.append(('pattern', pattern))
    for name, words in arrays:
        event, _ = trace_event(lines, f'drop {name} ')
        require(array_words(event) == words and fields(event)['capacity'] == push_capacity(len(words)),
                event)


def check_examples(cli, library, client):
    example = LIBRARY / 'distance.v'
    shape = 'frames 1 n=sum of lengths length unchanged capacity unchanged readers unchanged scratch 0'
    summary = invoke(cli, 'check', library)
    require(f'steps at_most {BOUND} {shape}' in summary, summary)
    trace = invoke(cli, 'trace', example)
    require(trace == (LIBRARY / 'distance.out').read_text(), 'saved distance trace differs')
    require('minimum-initial=7636' in invoke(cli, 'funding', example), 'distance funding differs')
    for option, limit, diagnostic in (
        ('--draw', '7635', 'need 5733 free steps, only 5732 guaranteed'),
        ('--cells', '24', 'need 25 cells, capacity 24'),
        ('--frames', '0', 'dispatch needs 1 frames, capacity 0'),
    ):
        error = invoke(cli, 'trace', example, option, limit, accept=False)
        require(diagnostic in error, error)

    for call in ('call editDistance(row, row, pattern, 0);',
                 'call editDistance(row, text, row, 0);'):
        client.write_text(example.read_text().replace(
            'call editDistance(row, text, pattern, 0);', call))
        error = invoke(cli, 'check', client, accept=False)
        require("'row' cannot be borrowed as both output and input" in error, error)

    source = library.read_text()
    library.write_text(source.replace(BOUND, '1'))
    error = invoke(cli, 'check', library, accept=False)
    require('cannot prove' in error, error)
    library.write_text(source)


def main():
    cli = cli_path(__doc__)
    with client_path('distance') as client:
        library = client.with_name('distance.vlib')
        check_examples(cli, library, client)

        for text, pattern, row, alias in (
            ([], [], [], False),
            ([], [], [88, 99], True),
            ([], [1, 2], [88, 99, MAX_WORD], False),
            ([1, 2], [], [88], False),
            ([MAX_WORD, 0, MAX_WORD], [MAX_WORD, 0, MAX_WORD], [9] * 4, True),
            ([1, 2, 3], [0, 2, 4], [7] * 3, False),
            ([0, 8, 1, 2, 9, 8], [1, 2], [7, 8, 9, 10], False),
            ([1, 1, 1], [1, 1, 1, 1], [7] * 5, False),
        ):
            check_case(cli, client, text, pattern, row, alias=alias)

        rng = Random(20261215)
        for _ in range(48):
            text = rng.choices((0, 1, 2, 3, MAX_WORD), k=rng.randrange(15))
            alias = rng.randrange(5) == 0
            pattern = text if alias else rng.choices((0, 1, 2, 3, MAX_WORD), k=rng.randrange(12))
            row = rng.choices((7, 8, MAX_WORD), k=max(0, len(pattern) + rng.randrange(-2, 5)))
            check_case(cli, client, text, pattern, row, alias=alias)
    print('Distance oracle, row preservation and resource checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
