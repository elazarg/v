#!/usr/bin/env -S python3 -B
"""Check ownership type annotations for both built-in loan shapes."""

import argparse
from pathlib import Path
import shutil
import tempfile

from loan import check_array, fixture, reject
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


def check_public_type(cli, path):
    path.with_name('delivery.vlib').write_text('''
      exits Delivery { Sent(loan(array)); }
      own fn package(loan(array)) returns Delivery { wrap Delivery.Sent; }
    ''')
    fixture(path, '''
      use "delivery.vlib";
      own fn attempt(array, word value) returns loan ( array ) { borrow append(value); }
      own fn collect(Delivery) returns array {
        match { Sent { match { ok {} full {} } } }
      }
      fn append(mut array out, word value) steps infer {
        try reserve out else return;
        push out value;
      }
    ''', '''
      array out; push out 11;
      let reply = call attempt(out, 29);
      let delivery = call package(reply);
      let out = call collect(delivery);
      drop out;
    ''')
    checked = invoke(cli, 'check', path)
    for row in ('returns loan(array)', 'on loan(array).ok', 'on loan(array).full',
                'on Delivery.Sent'):
        require(row in checked, checked)
    check_array(invoke(cli, 'trace', path).splitlines(), 'drop out ', [11, 29], 2)


def check_legacy_alias(cli, path):
    shutil.copy(LIBRARY / 'relay.vlib', path.parent)
    fixture(path, '''
      use "relay.vlib";
      own fn explicit(loan(array, array)) returns loan(array, array) {}
    ''', '''
      array src; push src 5;
      array dst; push dst 17;
      let reply = call relaySamples(dst, src, 2);
      let reply = call explicit(reply);
      let (dst, src) = call collectRelay(reply);
      drop dst; drop src;
    ''')
    checked = invoke(cli, 'check', path)
    require('own explicit(loan) returns loan ' in checked, checked)
    lines = invoke(cli, 'trace', path).splitlines()
    check_array(lines, 'drop dst ', [17, 7], 2)
    check_array(lines, 'drop src ', [5], 1)


def check_growing_gate(cli, path):
    declarations = '''
      fn append(mut array out, word x) returns word steps infer {
        try reserve out else return;
        push out x;
        return x;
      }
      fn forward(mut array out, word x) returns word steps at_most n + 20 {
        return call append(out, x);
      }
      own fn attempt(array, word value) returns loan(array) {
        borrow forward(value);
      }
      own fn recover(loan(array)) returns array { match { ok {} full {} } }
    '''
    body = '''
      array log;
      let attempt = call attempt(log, 17);
      let log = call recover(attempt);
      drop log;
    '''
    # The loan dispatch, operand and outer dispatch add three to the
    # published grant. Later savings cannot pay for entry.
    for cells, spent, words in ((1, 8, []), (2, 10, [17])):
        fixture(path, declarations, body, steps=24, cells=cells)
        lines = invoke(cli, 'trace', path).splitlines()
        call, _ = trace_event(lines, 'call attempt(log, 17) ')
        require(fields(call) == dict(need=23, spent=spent, returned=23 - spent, held=0), call)
        check_array(lines, 'drop log ', words, len(words))
        fixture(path, declarations, body, steps=23, cells=cells)
        reject(cli, path, 'need 23 free steps, only 22 guaranteed')
    fixture(path, declarations, body, cells=1, frames=2)
    reject(cli, path, 'dispatch needs 3 frames, capacity 2')
    # Starting at zero capacity can still require one fresh cell.
    fixture(path, declarations.replace('returns loan(array) {',
            'returns loan(array) prove { extra_cells <= 2*capacity; } {'))
    reject(cli, path, 'extra_cells: cannot prove')


def check_rejections(cli, path):
    for source, error in (
        ('own fn bad(loan(array)) returns loan {}',
         "expected 'loan', found 'loan(array)'"),
        ('own fn bad(loan(array)) returns (array, array) { match { ok {} full {} } }',
         "expected '(array, array)', found 'array'"),
        ('own fn bad(loan(array, array)) returns array { match { ok {} full {} } }',
         "expected 'array', found '(array, array)'"),
        ('own fn bad(array) returns loan(walk) {}', "expected 'array', found 'walk'"),
        ('own fn bad(array) returns loan(array, array, array) {}', "expected ')', found ','"),
        ('own fn bad(array) returns loan(array) { wrap loan(array).ok; }',
         "use borrow to construct a loan"),
        ('own fn bad(array) returns loan(array) { wrap loan.ok; }',
         'use borrow to construct a loan'),
    ):
        fixture(path, source)
        reject(cli, path, error)

    for body, error in (
        ('let loan(array) = call keep(data);', "expected '=', found '('"),
        ('let data = call keep(loan(array));', "expected ')', found '('"),
    ):
        fixture(path, 'own fn keep(array) returns array {}', body)
        reject(cli, path, error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as temporary:
        path = Path(temporary) / 'loan-shapes.v'
        check_public_type(cli, path)
        check_legacy_alias(cli, path)
        check_growing_gate(cli, path)
        check_rejections(cli, path)
    print('Ownership loan shape checks passed.')


if __name__ == '__main__':
    main()
