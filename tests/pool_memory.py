"""Measure Linux peak RSS in a fresh CLI process per pool. No trace is requested."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def measure(cli, folder, count, op='', repeats=0):
    path = folder / 'growing.v'
    with path.open('w') as src:
        print('pool steps 100000 cells 50000 slots 0 frames 0 { draw 100000; array a;', file=src)
        for i in range(count):
            print(f'push a {i};', file=src)
        src.write((op + '\n') * repeats)
        print('drop a; }', file=src)
    return profile(cli, path)


def profile(cli, path):
    stats = path.parent / 'usage'
    report = subprocess.check_output(
        ['/usr/bin/time', '-f', '%M %e', '-o', stats, cli, 'check', path],
        text=True, timeout=60,
    )
    rss, seconds = stats.read_text().split()
    return dict(peak_kib=int(rss), seconds=float(seconds), summary=report.splitlines()[-1])


def batch(cli, folder, visit):
    # Construct the source with one allocation so parsing does not dominate.
    path = folder / 'batch.v'
    path.write_text("""
pool steps 50000000 cells 50000000 slots 0 frames 2 {
  use "tickets.vlib";
  own fn grow(array, word n) returns array {
    call begin(n);
    match {
      Ready { call commit(42); }
      Refused {}
    }
  }
  fn edit(mut array dst, word x) steps infer {}
  fn batch(mut array dst, array src) steps infer {
    for x in src { call edit(dst, x); }
  }
  draw 50000000;
  array a;
  array b;
  let a = call grow(a, 2000000);
  """ + ("call batch(b, a);" if visit else "") + """
  drop a;
  drop b;
}
""")
    result = profile(cli, path)
    work = 8000017 if visit else 2000014
    if f'pool work<={work} ' not in result['summary']:
        raise SystemExit('unexpected batch work, check source setup and visit count')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', type=Path)
    parser.add_argument('--check', action='store_true', help='flag growth relative to the controls')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        rows = {f'push_{n}': measure(args.cli.resolve(), folder, n)
                for n in [1000, 2000, 4000, 6000]}
        rows['draw'] = measure(args.cli.resolve(), folder, 2000, 'draw 0;', 3000)
        rows['write'] = measure(args.cli.resolve(), folder, 2000, 'write a 0 1;', 3000)
        shutil.copy(Path(__file__).resolve().parents[1] / 'examples/library/tickets.vlib', folder)
        rows['source'] = batch(args.cli.resolve(), folder, False)
        rows['batch'] = batch(args.cli.resolve(), folder, True)
    print(json.dumps(rows, indent=2))
    if args.check:
        # Same-size source and live buffer for draw and write. A generous
        # margin tolerates parser noise and different allocator baselines.
        if rows['batch']['peak_kib'] > rows['source']['peak_kib'] + 32 * 1024:
            raise SystemExit('batch retained substantially more memory than the input alone')
        if rows['write']['peak_kib'] > rows['draw']['peak_kib'] + 32 * 1024:
            raise SystemExit('writes retained substantially more memory than draws')
        if rows['push_6000']['peak_kib'] > 4 * rows['push_2000']['peak_kib']:
            raise SystemExit('peak RSS grew too quickly with the number of pushes')


if __name__ == '__main__':
    main()
