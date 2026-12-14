#!/usr/bin/env -S python3 -B
"""Check distinct owner names in pool calls, including untaken branches."""

import argparse
from pathlib import Path
import tempfile

from selection_baseline import array_words, trace_event
from shortlist import ROOT, invoke, require


def fixture(path, body):
    path.write_text(f"""pool steps 100 cells 8 slots 0 frames 1 {{
  fn idle(mut array a) steps infer {{}}
  own fn keep(array, (array, array), word x, word y) returns (array, (array, array)) {{}}
  draw 100;
  array a; array b; array c;
  push a 11; push b 22; push c 33;
  word n = 1;
  {body}
  drop a; drop b; drop c; drop n;
}}
""")


def check_duplicates(cli, path):
    for call, expected in (
        ('let (a, (b, c)) = call keep(a, (b, a), 0, 0);', "duplicate input owner 'a'"),
        ('let (c, (b, c)) = call keep(a, (b, c), 0, 0);', "duplicate output owner 'c'"),
    ):
        for body in (call, f'if n == 0 {{ {call} }} else {{}};', f'call idle(a) else {{ {call} }};'):
            fixture(path, body)
            for command in ('check', 'trace'):
                error = invoke(cli, command, path, accept=False)
                require(expected in error, f'{command} expected {expected!r}, got {error.strip()!r}')


def check_reuse(cli, path):
    # Rebinding consumed names and reading the same scalar twice are valid.
    # Availability of a distinct handle still depends on the path taken.
    fixture(path, """
  let (b, (c, a)) = call keep(a, (b, c), word n, word n);
  call idle(a) else { let (a, (b, c)) = call keep(missing, (b, c), 0, 0); };
""")
    invoke(cli, 'check', path)
    lines = invoke(cli, 'trace', path).splitlines()
    for name, word in [('a', 33), ('b', 11), ('c', 22)]:
        event, _ = trace_event(lines, f'drop {name} ')
        require(array_words(event) == [word], event)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'test.v'
        check_duplicates(cli, path)
        check_reuse(cli, path)
    print('Owner alias checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
