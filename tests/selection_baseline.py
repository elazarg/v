"""Probe selection on fresh outputs with generous and exact-result cell budgets."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
FUNCTIONS = ('nsmallest', 'nlargest')
STEPS = 1_000_000
GENEROUS_SPARE = 512
SIZES = (0, 1, 8, 128)


@dataclass(frozen=True)
class Observation:
    status: str
    reserved: int
    work: int
    capacity: int
    peak: int

    def __str__(self):
        return f'{self.status}/{self.reserved}/{self.work}/{self.capacity}/{self.peak}'


def values(n):
    pattern = (8, 2, 8, 0, 4294967295, 4, 2, 0, 9, 8, 1, 1, 7)
    return [pattern[i % len(pattern)] for i in range(n)]


def program(fn, words, k, spare, *, selector='selection.vlib'):
    # Allocate the complete input in one transaction. Incremental pushes can
    # exceed the tight budget while the allocator holds both input buffers.
    return '\n'.join([
        f'pool steps {STEPS} cells {2 + len(words) + spare} slots 0 frames 8 {{',
        f'  use "{selector}";',
        '  use "tickets.vlib";',
        '  own fn seed(array, word width) returns array {',
        '    call begin(width);',
        '    match { Ready { call commit(0); } Refused {} }',
        '  }',
        f'  draw {STEPS};',
        '  array src;',
        f'  let src = call seed(src, {len(words)});',
        *(f'  write src {i} {word};' for i, word in enumerate(words)),
        '  array dst;',
        f'  call {fn}(dst, src, {k}) else {{}};',
        '  drop dst;',
        '  drop src;',
        '}',
    ])


def fields(line):
    return {name: int(value) for name, value in re.findall(r'(\w+)=(\d+)', line)}


def array_words(line):
    match = re.search(r'\bwords=(\[[^\]]*\])', line)
    if match is None:
        raise ValueError('missing words in trace')
    return json.loads(match[1])


def trace_event(lines, prefix):
    matches = [line.split(' | ', 1) for line in lines if line.startswith(prefix)]
    if len(matches) != 1 or len(matches[0]) != 2:
        raise ValueError(f'expected exactly one trace event for {prefix!r}')
    return matches[0]


def probe(cli, client, fn, words, k, spare, allow_full, *,
          selector='selection.vlib', verify_destination=False):
    client.write_text(program(fn, words, k, spare, selector=selector))
    result = subprocess.run([cli, 'trace', client], capture_output=True, text=True, timeout=20)
    if result.returncode or result.stderr:
        raise ValueError(result.stderr.strip() or f'trace exited {result.returncode}')

    lines = result.stdout.splitlines()
    before, ledger = trace_event(lines, 'array dst ')
    occupied = len(words) + 2
    if fields(before)['capacity'] != 0 or array_words(before) or fields(ledger)['cells'] != occupied:
        raise ValueError('expected a fresh destination and exactly two headers plus input capacity')

    source, _ = trace_event(lines, 'drop src ')
    if array_words(source) != words or fields(source)['capacity'] != len(words):
        raise ValueError('input values or capacity changed')

    call, ledger = trace_event(lines, f'call {fn}(dst, src, {k}) -> ')
    status = call.split(' -> ', 1)[1].split()[0]
    call_fields, ledger_fields = fields(call), fields(ledger)
    actual = array_words(call)
    expected = sorted(words, reverse=fn == 'nlargest')[:k]
    if status == 'ok':
        if actual != expected:
            raise ValueError('successful selection disagreed with Python sorting')
    elif status == 'full':
        if not allow_full or not expected or actual or call_fields['capacity'] != 0:
            raise ValueError('unexpected refusal or refusal modified the fresh destination')
    else:
        raise ValueError(f'unexpected call status {status!r}')

    capacity = call_fields['capacity']
    if verify_destination:
        destination, _ = trace_event(lines, 'drop dst ')
        if array_words(destination) != actual or fields(destination)['capacity'] != capacity:
            raise ValueError('destination after the call disagreed with the call trace')
    total = ledger_fields['cells']
    peak = ledger_fields.get('during', total)
    if (call_fields['length'] != len(actual) or len(actual) > capacity
            or total != occupied + capacity or not total <= peak <= occupied + spare):
        raise ValueError('trace storage accounting disagreed with the cell budget')

    return Observation(status, call_fields['reserved'], ledger_fields['work'],
                       capacity, peak - occupied)


def require_edge_cases(cli, client, *, selector='selection.vlib'):
    for fn in FUNCTIONS:
        late = [2, 8, 1] if fn == 'nsmallest' else [8, 2, 9]
        for words, k, spare, status in (
            (late, 2, 2, 'ok'),
            (late, 0, 0, 'ok'),
            (late, 2, 1, 'full'),
            (late, 4294967295, len(late), 'ok'),
        ):
            try:
                result = probe(cli, client, fn, words, k, spare, status == 'full',
                               selector=selector, verify_destination=True)
                capacity = min(k, len(words)) if status == 'ok' else 0
                if result.status != status or result.capacity != capacity or result.peak != capacity:
                    raise ValueError(f'expected {status} with capacity and peak {capacity}, got {result}')
            except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as err:
                raise SystemExit(f'{fn} words={words} k={k} spare={spare}: {err}') from err


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path, nargs='?', default=ROOT / '.lake/build/bin/v')
    parser.add_argument('--require-tight', action='store_true',
                        help='require success and exact-result storage under both budgets')
    parser.add_argument('--heap', action='store_true',
                        help='use heap selectors and verify both budgets and edge cases')
    args = parser.parse_args()
    cli = args.cli.resolve()
    selector = 'heap.vlib' if args.heap else 'selection.vlib'
    libraries = [selector, 'tickets.vlib']
    if args.heap:
        libraries.append('descent.vlib')
    print(f'Generous budget has {GENEROUS_SPARE} spare cells. Tight budget has min(k, n).')
    print('Each result is status/reserved steps/call work/output capacity/peak extra cells.')
    print('A single result applies to both selectors. Otherwise order is nsmallest, nlargest.')
    print('   n    k spare  generous                     tight')
    refusals = []
    excessive = []
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for library in libraries:
            shutil.copyfile(ROOT / 'examples/library' / library, folder / library)
        client = folder / 'client.v'
        for n in SIZES:
            words = values(n)
            for k in sorted({0, 1, 3, n, n + 1}):
                observations = []
                for tight, spare in ((False, GENEROUS_SPARE), (True, min(k, n))):
                    row = []
                    for fn in FUNCTIONS:
                        try:
                            result = probe(cli, client, fn, words, k, spare, tight and k < n,
                                           selector=selector, verify_destination=args.heap)
                        except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as err:
                            raise SystemExit(f'{fn} n={n} k={k} spare={spare}: {err}') from err
                        row.append(result)
                        if result.status == 'full':
                            refusals.append((fn, n, k))
                        if result.peak > min(k, n):
                            excessive.append((fn, n, k))
                    observations.append(str(row[0]) if row[0] == row[1] else ', '.join(map(str, row)))
                generous, tight = observations
                print(f'{n:4} {k:4} {min(k, n):5}  {generous:28} {tight}')
        print(f'Tight refusals across both selectors: {len(refusals)}')
        print(f'Generous calls exceeding result space: {len(excessive)}')
        if args.require_tight or args.heap:
            if refusals or excessive:
                raise SystemExit(1)
            require_edge_cases(cli, client, selector=selector)


if __name__ == '__main__':
    main()
