"""Small controls for the core review. Report changes without requiring old defects."""

from pathlib import Path
from statistics import median
from subprocess import PIPE, STDOUT, run
from tempfile import TemporaryDirectory
from time import perf_counter


CLI = Path(__file__).resolve().parents[2] / '.lake/build/bin/v'


def reservation_order(folder):
    """Combining requests can change the result under the same cell limit."""
    for widths in [(2,), (1, 1)]:
        calls = ' '.join(f'let a = call append(a, {w});' for w in widths)
        for cells in [3, 4]:
            path = folder / 'order.v'
            path.write_text('''pool steps 80 cells %d slots 0 frames 1 {
              own fn append(array, word width) returns array {
                reserve width; match { ready { fill 7; } refused {} }
              }
              draw 80; array a; %s drop a;
            }''' % (cells, calls))
            result = run([CLI, 'trace', path.name], cwd=folder, text=True,
                         stdout=PIPE, check=True, timeout=15)
            lines = result.stdout.splitlines()
            drop = next(line for line in lines if line.startswith('drop a '))
            print(f'widths={widths} cells={cells}   {drop.split(" | ")[0]}   {lines[-1]}')


def probe(folder, label, source, *args, repeats=1, may_reject=False):
    suffix = '.v' if source.startswith('pool ') else '.vlib'
    path = folder / ('example' + suffix)
    path.write_bytes(source.encode())
    command = ['quote', path.name, *args] if args else ['check', path.name]
    times = []
    for _ in range(repeats):
        start = perf_counter()
        result = run([CLI, *command], cwd=folder, text=True, stdout=PIPE, stderr=STDOUT, timeout=15)
        times.append(1000 * (perf_counter() - start))
        if result.returncode != 0 and not (may_reject and result.returncode == 1):
            raise RuntimeError(f'{label} exited with {result.returncode}\n{result.stdout}')
    output = result.stdout.replace(str(folder) + '/', '').strip().splitlines()
    print(f'{label:25} {median(times):7.1f} ms   {output[0] if result.returncode else output[-1]}')


def controls(folder):
    probe(folder, 'word cap 100', '''fn id(word x) returns word steps at_most 100 { return x; }
        fn useId(word x) returns word steps infer { return id(x); }''')
    for literal in [1, 2]:
        probe(folder, f'pool test against {literal}', '''pool steps 100 cells 8 slots 0 frames 1 {
          draw 100; array a; push a 5;
          if len(a) == %d { drop a; } else { };
        }''' % literal, may_reject=True)

    for branches in [8, 16]:
        body = 'if x == 0 { set a = a; } else { set a = a; } ' * branches
        for promise in ['', 'ensures result == x']:
            probe(folder, f'branches {branches}, exact={bool(promise)}',
                  f'fn f(word x) returns word steps infer {promise} {{ let a = x; {body} return a; }}',
                  may_reject=bool(promise))

    chain = '''own fn f0(array, word n) returns array {
        reserve n; match { ready { fill 0; } refused {} }
    }'''
    for i in range(1, 5):
        chain += f'\nown fn f{i}(array, word n) returns array {{ call f{i-1}(n); call f{i-1}(n); }}'
        probe(folder, f'reserve chain {i}', chain)

    for depth in [18, 20, 22]:
        types = 'linear T0 { A(array); }\n' + ''.join(
            f'linear T{i} {{ A(T{i-1}, T{i-1}); }}\n' for i in range(1, depth + 1))
        for pair in [False, True]:
            inputs = f'T{depth}, T{depth}' if pair else f'T{depth}'
            output = f'({inputs})' if pair else inputs
            probe(folder, f'type {depth}, pair={pair}', types +
                  f'own fn f({inputs}) returns {output} {{}}', repeats=3)

    for count in [40, 80, 160]:
        words = ''.join(f'word w{i} = 1; ' for i in range(count))
        probe(folder, f'owner locals {count}', f'own fn f(array) returns array {{ {words} }}', repeats=3)

    for price in ['20*n', '20*n*n']:
        source = '''fn insert(mut array d, word x) steps at_most %s + 30 {
          try reserve d else return; push d x;
        }
        fn batch(mut array d, array s) steps infer {
          for x in s { call insert(d, x); }
        }''' % price
        for size in [10_000, 100_000, 1_000_000]:
            probe(folder, f'quote {price}, {size}', source,
                  'batch', 'direct', '0', '0', str(size), repeats=3)


if __name__ == '__main__':
    with TemporaryDirectory() as work:
        reservation_order(Path(work))
        controls(Path(work))
