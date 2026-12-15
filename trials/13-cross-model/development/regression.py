"""Exercise boundary values, longer tables and public exports on today's checker."""

import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TRIAL = HERE.parent
sys.path.insert(0, str(TRIAL))
from score import checked, outputs, run_pair, score
from shortlist import invoke, require

EOP = 1 << 31
MAX_WORD = (1 << 32) - 1
EXPORTS = ['opA', 'opB']


def inputs():
    for x in (65535, 65536, 65537, 131071, 131072, EOP + 1):
        yield f'crosses {x}', [x - 3, 3, x, EOP + 2], (x, 0), (x, 0)
        yield f'ends at {x}', [x - 5, 3, x - 2, EOP + 2], (x, 0), (x, 0)
        yield f'starts at {x}', [x, 3, x + 3, EOP + 2], (x, 0), (x, 0)

    yield 'crosses largest boundary', [MAX_WORD - 2, 2, MAX_WORD, 1], (MAX_WORD, 0), (MAX_WORD, 0)
    yield 'ends at top of address space', [MAX_WORD - 5, 4, MAX_WORD - 1, EOP + 2], (EOP, 0), (EOP, 0)
    yield 'second descriptor wraps', [MAX_WORD - 5, 4, MAX_WORD - 1, EOP + 3], (EOP, 0), (EOP, 0)

    # Each descriptor splits into four pieces. The table fits exactly, and
    # removing one slot tests failure without writes. Preserve the odd tail.
    live = [word for i in range(32) for word in (65520 + i * 65537, EOP + 20)]
    for slots in (127, 128, 129):
        spare = slots - len(live) // 2
        words = live + [123, EOP] + [456, 789] * (spare - 1) + [MAX_WORD]
        yield f'growth with {slots} slots', words, (0, 5), (65537, 0)

    # An odd, full table compacts many adjacent descriptors across several
    # absolute boundaries and includes two packet ends.
    words = [word for i in range(256)
             for word in (65024 + i * 11, 11 + (EOP if i in (63, 199) else 0))]
    yield 'long adjacent chain', words + [12345], (65537, 0), (131072, 120)


def schedules():
    for name, words, first, second in inputs():
        for order in (EXPORTS, EXPORTS[::-1]):
            args = [first, second]
            yield f'{name}, {order[0]} first', [words, order, args, list(outputs(words, order, args))]


def public_names(cli, library):
    return sorted(line.split('(', 1)[0] for line in invoke(cli, 'check', library).splitlines())


def failures(cli, library, rows):
    diagnostic = checked(cli, library)
    require(diagnostic is None, f'{library.name}: {diagnostic}')
    with TemporaryDirectory() as tmp:
        provider = Path(tmp) / 'provider.vlib'
        shutil.copyfile(library, provider)
        return [name for name, row in rows if not run_pair(cli, provider.with_suffix('.v'), row)]


def truncation_source(source):
    signature = 'fn opB(mut array a, word x, word y) returns word steps at_most 160*n + 128 {\n'
    comparison = '(cs / x == (ns + nc - 1) / x)'
    require(source.count(signature) == source.count(comparison) == 1,
            'could not locate the original merge boundary check')
    return source.replace(signature, signature + '  let boundary = x % 65536;\n').replace(
        comparison, '(cs / boundary == (ns + nc - 1) / boundary)')


def regression(cli, tmp):
    author = TRIAL / 'attempt-1.vlib'
    rows = list(schedules())
    example = [65533, 3, 65536, EOP + 2]
    focused = dict(rows)['crosses 65536, opB first']
    require(focused[0] == example and focused[3] == [[2, example], [2, example]], focused)

    for library in (author, HERE / 'table.vlib', HERE / 'amortized.vlib'):
        names = public_names(cli, library)
        require(names == EXPORTS, f'{library}: expected {EXPORTS}, found {names}')
        failed = failures(cli, library, rows)
        require(not failed, f'{library}: failed {failed}')
        print(f'{library.name}: {len(rows)}/{len(rows)} development schedules, exactly two exports')

    source = author.read_text()
    truncated = tmp / 'truncated.vlib'
    truncated.write_text(truncation_source(source))
    require(public_names(cli, truncated) == EXPORTS, 'truncation changed the exports')
    archived = json.loads((TRIAL / 'cases.json').read_text())
    result = score(cli, truncated, archived)
    require(result == dict(accepted=True, passed=len(archived)), f'truncation on archived schedules: {result}')
    failed = failures(cli, truncated, rows)
    require('crosses 65536, opB first' in failed, 'development schedules missed the truncated boundary')
    print(f'truncation: {len(archived)}/{len(archived)} archived schedules, '
          f'{len(rows) - len(failed)}/{len(rows)} development schedules')

    extra = tmp / 'extra.vlib'
    require(source.count('export opA, opB;') == 1, 'could not locate the original exports')
    extra.write_text(source.replace('export opA, opB;', 'export opA, opB, unexpected;') +
                     '\nfn unexpected(word x) returns word steps infer { return x; }\n')
    names = public_names(cli, extra)
    require(names == [*EXPORTS, 'unexpected'], f'extra-export control: expected a third export, found {names}')
    failed = failures(cli, extra, rows)
    require(not failed, f'extra-export control: failed behavioral schedules {failed}')
    print('extra export: resource and behavioral checks passed, export check detected the third name')


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        regression(Path(sys.argv[1]).resolve(), Path(tmp))
