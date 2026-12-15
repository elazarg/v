"""Compare both markChanges providers to a common-prefix reference."""

from itertools import product
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tests'))
from bounded import trace
from duplex import array_drop
from selection_baseline import array_words, fields, trace_event
from shortlist import invoke, require


def cases():
    left = [0, 2**32 - 1, 5, 0]
    right = [2**32 - 1, 2**32 - 1, 0, 0]
    for d, a, b in product(range(5), repeat=3):
        yield [71 + i for i in range(d)], left[:a], right[:b]
    for d, a in product(range(5), repeat=2):
        yield [2**32 - 1] * d, left[:a], None


def buffers(i, dst, left, right):
    values = {f'dst{i}': dst, f'x{i}': left}
    if right is not None:
        values[f'y{i}'] = right
    return values


def make_pool():
    body = ['pool steps 200000 cells 20 slots 0 frames 1 {',
            '  use "provider.vlib";', '  draw 200000;']
    for i, sample in enumerate(cases()):
        arrays = buffers(i, *sample)
        for name, words in arrays.items():
            body.append(f'  array {name};')
            body.extend(f'  push {name} {x};' for x in words)
        y = f'x{i}' if sample[2] is None else f'y{i}'
        body.append(f'  call markChanges(dst{i}, x{i}, {y});')
        body.extend(f'  drop {name};' for name in arrays)
    return '\n'.join(body + ['}', ''])


def capacity(words):
    return 1 << (len(words) - 1).bit_length() if words else 0


def check_pool(cli, path, *, control=False):
    lines = invoke(cli, 'trace', path).splitlines()
    work = []
    failures = 0
    for i, (dst, left, right) in enumerate(cases()):
        arrays = buffers(i, dst, left, right)
        if right is None:
            right = left
        mask = [int(x != y) for x, y in zip(left, right)][:len(dst)]
        output = mask + dst[len(mask):]
        call, ledger = trace_event(lines, f'call markChanges(dst{i},')
        got, state = fields(call), fields(ledger)
        n = len(dst) + len(left) + len(right)
        correct = got.get('result') == sum(mask) and array_words(call) == output
        require(correct == (not control or not mask), call)
        failures += int(not correct)
        require(got['reserved'] <= 50*n + 20, call)
        require(got['spent'] + got['returned'] == got['reserved'], call)
        cells = sum(1 + capacity(v) for v in arrays.values())
        require(state['cells'] == state.get('during', cells) == cells, ledger)
        require(state['work'] == got['spent'] + 1 and state['held'] == 0, ledger)
        for name, words in arrays.items():
            array_drop(lines, name, output if not control and name == f'dst{i}' else words, capacity(words))
        work.append(got['spent'])
    require('cells=0' in lines[-2], lines[-2])
    return work, failures


def check_example(cli, client, reverse):
    accesses = [event for i in ([1, 0] if reverse else [0, 1])
                for event in (f'load left {i}', f'load right {i}', f'store {i}')]
    lines = trace(cli, client, accesses * 2)
    calls = [line for line in lines if line.startswith('call markChanges(')]
    require(len(calls) == 2, calls)
    for line, count, words, spent in zip(calls, [1, 0], [[0, 1, 9, 10], [0, 0]],
                                         [98, 84] if reverse else [73, 66]):
        got = fields(line)
        require(got['result'] == count and array_words(line) == words, line)
        require(got['spent'] == spent, line)


def wrong_provider(cli, path, reference):
    """A valid substitution for resource purposes that ignores its job."""
    provider = path.with_name('provider.vlib')
    provider.write_text("""export markChanges;
fn markChanges(mut array output, array left, array right) returns word steps infer {
  return 0;
}
""")
    invoke(cli, 'check', provider, '--against', reference, 'markChanges')
    _, failures = check_pool(cli, path, control=True)
    require(failures == 80, failures)
    return failures


def main(cli):
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        path = folder / 'probe.v'
        path.write_text(make_pool())
        measurements = []
        client = folder / 'client.v'
        shutil.copyfile(HERE / 'client.v', client)
        providers = (HERE / 'provider.vlib', HERE / 'reverse.vlib')
        for provider, reference in (providers, providers[::-1]):
            shutil.copyfile(provider, folder / 'provider.vlib')
            invoke(cli, 'check', provider, '--against', reference, 'markChanges')
            check_example(cli, client, provider == providers[1])
            work, _ = check_pool(cli, path)
            measurements.append(work)
        failures = wrong_provider(cli, path, providers[0])
        a, b = measurements
        print(f'Change detection passed {len(a)} cases per provider, '
              f'{sum(x != y for x, y in zip(a, b))} different work receipts.')
        print(f'Resource-compatible control missed required writes in {failures} cases.')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve(strict=True))
