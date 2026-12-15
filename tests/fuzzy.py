#!/usr/bin/env -S python3 -B
"""Observe every exit of the scratch-based edit-distance service."""

from random import Random

from distance import matrix
from library_cases import array_source, cli_path, client_path, push_capacity
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, invoke, require


# Record the exit separately, so even a failure with an empty report is visible.
OBSERVER = """
  own fn observe(Similarity, array) returns (((array, array), array), array) {
    match first {
      Scored { second { commit(1); } }
      NoSpace { second { commit(2); } }
      TooLong { second { commit(3); } }
      NoReport { second { commit(4); } }
    }
    match second { ok {} short {} }
  }
"""


def check(cli, path, text, pattern, mode, limit, extra, report=(98, 97)):
    # Build the largest input first to cover any transient reallocation.
    arrays = sorted([('text', text), ('pattern', pattern), ('report', report),
                     ('marker', [0])], key=lambda pair: -len(pair[1]))
    live = sum(1 + push_capacity(len(words)) for _, words in arrays)
    source = [f'pool steps 200000 cells {live + extra} slots 0 frames 2 {{',
              'use "fuzzy.vlib";', OBSERVER, 'draw 200000;']
    for name, words in arrays:
        source.extend(array_source(name, words))
    source.extend([f'let r = call compareWords(((text, pattern), report), {mode}, {limit});',
                   'let (((text, pattern), report), marker) = call observe(r, marker);',
                   'drop marker;', 'drop text;', 'drop pattern;', 'drop report;', '}'])
    path.write_text('\n'.join(source) + '\n')
    lines = invoke(cli, 'trace', path).splitlines()
    expected = list(report)
    width = len(pattern) + 1
    if not report:
        status = 4
    elif width > limit:
        status = 3
    elif width + 1 > extra:
        status = 2
    else:
        status = 1
        table = matrix(text, pattern, mode)
        expected[0] = min(row[-1] for row in table) if mode else table[-1][-1]
    for name, words in [('marker', [status]), ('text', text), ('pattern', pattern),
                        ('report', expected)]:
        actual = array_words(trace_event(lines, f'drop {name} ')[0])
        require(actual == words, (actual, words, lines))
    event, ledger = map(fields, trace_event(lines, 'call compareWords('))
    peak = {1: width + 1, 2: min(extra, 1), 3: 0, 4: 0}[status]
    require(ledger['cells'] == live and ledger.get('during', live) == live + peak, ledger)
    require(event['need'] == event['spent'] + event['returned'] and
            ledger['work'] == event['spent'] and ledger['held'] == 0, event)


def main():
    cli = cli_path(__doc__)
    example = LIBRARY / 'fuzzy.v'
    for cells, expected in [(20, [99]), (21, [1]), (23, [1])]:
        lines = invoke(cli, 'trace', example, '--cells', str(cells)).splitlines()
        require(array_words(trace_event(lines, 'drop report ')[0]) == expected, lines)
    with client_path('fuzzy', 'distance') as path:
        check(cli, path, [], [], 0, 0, 0, report=())
        check(cli, path, [], [], 1, 1, 2)
        check(cli, path, [1], [2], 1, 2, 0)
        rng = Random(170)
        for _ in range(12):
            text = [rng.randrange(4) for _ in range(rng.randrange(9))]
            pattern = [rng.randrange(4) for _ in range(rng.randrange(9))]
            width = len(pattern) + 1
            check(cli, path, text, pattern, 0, width, width + 1)
            check(cli, path, text, pattern, 1, width + 5, width + 1)
            check(cli, path, text, pattern, 0, width, width)
            check(cli, path, text, pattern, 0, width - 1, width + 1)
    print('Fuzzy search checks passed.')


if __name__ == '__main__':
    main()
