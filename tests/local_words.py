#!/usr/bin/env -S python3 -B
"""Exercise price substitution, scope, owner projection and scratch cleanup."""

import argparse
from pathlib import Path
import tempfile

from loan import check_array, check_summary, fixture, reject, total
from shortlist import ROOT, invoke, require


def check_alias_frames(cli, path):
    # A helper call on the zero arm makes the distinction observable
    # even with no capacity-changing instruction in the program.
    declarations = """
      own fn slow(array) returns array {}
      own fn act(array, word k) returns array
      prove { when k == 1 frames <= 1; } {
        word alias = k;
        if alias == 0 { call slow(); } else {}
      }
    """
    body = 'array data; push data 6; let data = call act(data, 1); drop data;'
    for expr in ('k', 'min(k, k)', 'k / 1', 'min(4294967295, k)'):
        fixture(path, declarations.replace('alias = k;', f'alias = {expr};'), body,
                cells=2, frames=1)
        check_summary(cli, path, cells=2, frames=1)
        check_array(invoke(cli, 'trace', path).splitlines(), 'drop data ', [6], 1)

    capped = declarations.replace('alias = k;', 'alias = min(k, len(self) / 2);')
    fixture(path, capped, body, cells=2, frames=2)
    reject(cli, path, 'frames: need 2, cap 1')
    # A one-element array actually takes the slow arm at k = 1.
    fixture(path, capped.replace('frames <= 1', 'frames <= 2'), body, cells=2, frames=2)
    check_summary(cli, path, cells=2, frames=2)
    check_array(invoke(cli, 'trace', path).splitlines(), 'drop data ', [6], 1)


def check_prices(cli, path):
    decl = """
      own fn fillFromLength(array, word limit, word marker) returns array
      prove { grant <= capacity + limit + 8, frames <= 1; } {
        word count = min(len(self), limit);
        reserve count;
        match { ready { fill marker; } refused {} }
      }
    """
    body = """
      array a; push a 2; push a 3;
      let a = call fillFromLength(a, 7, 41);
      drop a;
    """
    fixture(path, decl, body, steps=19, cells=7, frames=1)
    price = check_summary(cli, path, cells=7, frames=1)
    require('verified grant <= capacity + limit + 8' in price, price)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop a ', [2, 3, 41, 41], 4)
    total(lines, free=0, work=19)
    fixture(path, decl.replace('limit + 8', 'limit + 7'))
    reject(cli, path, 'grant: cannot prove')

    # The inner binding adds a parameter at the front. Exercise both
    # shifted outer references and an exact intermediate larger than a word.
    fixture(path, """
      own fn record((array, array), array, word limit, word marker)
          returns ((array, array), array) {
        word picked = min(len(first.second), limit);
        word total = min(picked, 4294967297 / 2);
        second { commit(marker, picked, total); match { ok {} short {} } }
      }
    """, """
      array a; array b; push b 9; push b 4;
      array report; push report 0; push report 0; push report 0; push report 66;
      let ((a,b),report) = call record((a,b),report,4,71);
      drop report; drop b; drop a;
    """, steps=42, cells=12, frames=1)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop report ', [71, 2, 2, 66], 4)
    total(lines, free=0, work=42)


def check_cleanup(cli, path):
    # Release the old array and let the new array escape. Funding only
    # through the reorder must fail at cleanup, without taking the else arm.
    decl = """
      own fn exchange(array) returns array {
        scratch { reorder (fresh, old) to (old, fresh); } else {}
      }
    """
    body = 'array a; push a 8; let a = call exchange(a); drop a;'
    fixture(path, decl, body, steps=8, cells=3, frames=1)
    check_summary(cli, path, cells=3, frames=1)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop a ', [], 0)
    total(lines, free=0, work=8)
    fixture(path, decl, body, steps=6, cells=3, frames=1)
    reject(cli, path, 'need 4 free steps, only 3 guaranteed')
    fixture(path, decl, body, steps=6, cells=2, frames=1)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop a ', [8], 1)
    total(lines, free=0, work=6)


def check_escaping_growth(cli, path):
    # The scope releases the original array. All three new cells escape.
    fixture(path, """
      exits Moved { Out(array); }
      own fn exchange(array) returns Moved {
        scratch {
          first { reserve 3; match { ready { fill 4; } refused {} } }
          reorder (fresh, old) to (old, fresh);
        } else {}
        wrap Moved.Out;
      }
      own fn take(Moved) returns array { match { Out {} } }
    """, """
      array a; let result = call exchange(a);
      let a = call take(result); drop a;
    """, steps=16, cells=5, frames=1)
    checked = check_summary(cli, path, cells=5, frames=1)
    row = next(line for line in checked.splitlines() if line.startswith('  on Moved.Out '))
    require(row.endswith('growth at_most capacity + 3'), row)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop a ', [4, 4, 4], 3)
    total(lines, free=0, work=16)


def check_rejections(cli, path):
    for owner, stmt, error in (
        ('array', 'word k = 2;', "duplicate word 'k'"),
        ('array', 'word n = k; word n = 0;', "duplicate word 'n'"),
        ('array', 'word n = min(k, len(self) / 0);', 'positive natural number divisor'),
        ('array', 'word n = 4294967296;', 'local count needs a word bound'),
        ('array', 'if k == missing {} else {}', "unknown word 'missing'"),
        ('array', 'if 0 == 0 {} else { commit(missing); }', "unknown word 'missing'"),
        ('array', 'scratch {} else { wrap patch.ok; }', 'use commit'),
        ('array', 'commit();', 'natural number or word parameter'),
        ('array, array', 'word n = min(k, len(other));', "unknown owner component"),
        ('array, array', 'commit(0);', "expected 'array'"),
        ('Hidden', 'word n = min(k, len(self));', "len requires an array"),
        ('Hidden', 'word n = min(k, len(first));', "cannot project 'first'"),
    ):
        fixture(path, f'linear Hidden {{ Data(array, array); }}\n'
                      f'own fn invalid({owner}, word k) returns array {{ {stmt} }}')
        reject(cli, path, error)

    # A sibling import at pool scope must never leak into a library.
    (path.parent / 'other.vlib').write_text('own fn hidden(array) returns array {}')
    for stmt in ('if 0 == 0 {} else { call hidden(); }', 'scratch {} else { call hidden(); }',
                 'scratch { first { call hidden(); } } else {}'):
        (path.parent / 'client.vlib').write_text(f'own fn bad(array) returns array {{ {stmt} }}')
        fixture(path, 'use "other.vlib"; use "client.vlib";')
        reject(cli, path, "ownership function 'hidden' is not visible")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / 'local.v'
        check_alias_frames(cli, path)
        check_prices(cli, path)
        check_cleanup(cli, path)
        check_escaping_growth(cli, path)
        check_rejections(cli, path)
    print('Local word and scratch checks passed.')


if __name__ == '__main__':
    main()
