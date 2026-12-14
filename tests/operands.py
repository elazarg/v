#!/usr/bin/env -S python3 -B
"""Compare owning expression operands with ordinary local word bindings."""

import argparse
from pathlib import Path
import shutil
import tempfile

from duplex import receipt
from loan import check_array, fixture, reject
from loan_results import CALLEES
from shortlist import LIBRARY, ROOT, invoke, require


def compare(cli, path, sources, body, cells):
    reports = []
    for source in sources:
        fixture(path, source, body, cells=cells)
        reports.append(tuple(invoke(cli, command, path) for command in ('check', 'funding', 'trace')))
    require(reports[0] == reports[1], reports)
    return reports[0][2].splitlines()


def check_frame(cli, path):
    shutil.copyfile(LIBRARY / 'sample-log.vlib', path.with_name('sample-log.vlib'))
    library = path.with_name('operands.vlib')
    inline = (LIBRARY / library.name).read_text()
    expr = 'min(width, width - min(len(self), width))'
    explicit = inline.replace(f'call contract appendSamples({expr},',
                              f'word count = {expr}; call contract appendSamples(count,')
    require(explicit != inline, inline)
    client = (LIBRARY / 'operands.v').read_text()
    for cells, gate, spent, words in (
        (7, 18, 18, [11, 19, 4294967295, 4294967295]),
        (6, 16, 14, [11, 19]),
    ):
        reports = []
        for source in (inline, explicit):
            library.write_text(source)
            program = client.replace('cells 7', f'cells {cells}')
            path.write_text(program)
            checked = invoke(cli, 'check', path)
            require('verified grant <= capacity + width + 19' in checked, checked)
            require('uses contract appendSamples' in checked, checked)
            funding = invoke(cli, 'funding', path)
            require(f'minimum-first-draw={6 + gate} ' in funding and
                    funding.endswith(f'gate={gate}\n'), funding)
            trace = invoke(cli, 'trace', path)
            reports.append((checked, funding, trace))
            lines = trace.splitlines()
            receipt(lines, 'call completeFrame(', need=gate, spent=spent, returned=gate - spent,
                    held=0, cells=len(words) + 1, peak=7 if cells == 7 else 3)
            check_array(lines, 'drop frame ', words, len(words))
            path.write_text(program.replace('draw 24;', f'draw {5 + gate};'))
            reject(cli, path, f'need {gate} free steps, only {gate - 1} guaranteed')
        require(reports[0] == reports[1], reports)
    library.write_text(inline.replace('width + 19', 'width + 18'))
    reject(cli, path, 'grant: cannot prove')


def check_edits(cli, path):
    # Some operands use outer parameters after local bindings shift their
    # indices. The saved value uses the original length before trim or reserve.
    head = """
      own fn write(array, word x, word y) returns array {
        commit(x, y);
        match { ok {} short {} }
      }
      own fn edit(array, word min, word len, word select) returns array {
        word operand = min;
    """
    inline = """
        save min(len(self), len) + 1;
        take saved;
        trim min(min, len(self)) from front;
        match { ok {} short {} }
        reserve min(len(self), operand);
        match { ready { fill select + 1; } refused {} }
        call write(saved + 1, select(len > 0, min(len(self), len), 0));
        commit(min(len(self), len), saved, select + 1, 17);
        match { ok {} short {} }
    """
    explicit = """
        word start = min(len(self), len) + 1;
        save start;
        take saved;
        word front = min(min, len(self));
        trim front from front;
        match { ok {} short {} }
        word count = min(len(self), operand);
        reserve count;
        match { ready { word marker = select + 1; fill marker; } refused {} }
        word left = saved + 1;
        word right = select(len > 0, min(len(self), len), 0);
        call write(left, right);
        word length = min(len(self), len);
        word next = select + 1;
        commit(length, saved, next, 17);
        match { ok {} short {} }
    """
    for count, extra, expected in (
        (1, '', [5, 3, 0]), (0, '', [5, 3, 9]), (1, 'push a 10;', [4, 5, 0, 17]),
    ):
        body = f"""
          array a; push a 7; push a 8; push a 9; {extra}
          let a = call edit(a, {count}, 10, 4294967295);
          drop a;
        """
        lines = compare(cli, path, [head + code + '}' for code in (inline, explicit)], body, 12)
        check_array(lines, 'drop a ', expected, 4)


def check_loans(cli, path):
    # In all three spellings the projections in the operands start from
    # the entire incoming pair. The selector only focuses the actual loan.
    head = CALLEES + """
      fn add(mut array buf, word n) steps infer {
        for x in buf { set x = x + n; }
      }
      own fn record(array, array, word cap) returns (array, array) {
    """
    inline = """
        borrow first.result(min(len(second), cap)) into previous;
        borrow second.add(previous + min(len(first), cap));
        borrow second.grow(min(len(second), cap) + 10) then word value {
          borrow first.add(value + min(len(second), cap));
        } else {
          borrow first.add(previous + 1);
        };
    """
    explicit = """
        word n = min(len(second), cap);
        borrow first.result(n) into previous;
        word bump = previous + min(len(first), cap);
        borrow second.add(bump);
        word item = min(len(second), cap) + 10;
        borrow second.grow(item) then word value {
          word yes = value + min(len(second), cap);
          borrow first.add(yes);
        } else {
          word no = previous + 1;
          borrow first.add(no);
        };
    """
    body = """
      array a; push a 3; push a 4;
      array b; push b 8;
      let (a,b) = call record(a,b,10);
      drop a; drop b;
    """
    for cells, left, right in ((7, [16, 17], [11, 11]), (6, [5, 6], [11])):
        lines = compare(cli, path, [head + code + '}' for code in (inline, explicit)], body, cells)
        check_array(lines, 'drop a ', left, 2)
        check_array(lines, 'drop b ', right, len(right))


def check_prices(cli, path):
    # Ordinary names and literals, including parenthesized ones, cost no
    # extra ticks. A three-node calculation adds four, even on a short edit.
    for op, grant, value in [('x', 6, 7), ('(x)', 6, 7), ('(2)', 6, 2), ('x + 1', 10, 8)]:
        decl = f"""
          own fn stamp(array, word x) returns array
          prove {{ grant <= {grant}, extra_cells <= 0, frames <= 1; }} {{
            commit({op}); match {{ ok {{}} short {{}} }}
          }}
        """
        for setup, cells, price, expected in (
            ('push a 0;', 2, grant, [value]), ('', 1, grant - 2, []),
        ):
            fixture(path, decl, f'array a; {setup} let a = call stamp(a,7); drop a;',
                    steps=price + 2*cells, cells=cells, frames=1)
            lines = invoke(cli, 'trace', path).splitlines()
            receipt(lines, 'call stamp(', need=price, spent=price, returned=0, held=0,
                    cells=cells, peak=cells)
            check_array(lines, 'drop a ', expected, cells - 1)
        fixture(path, decl.replace(f'grant <= {grant}', f'grant <= {grant - 1}'))
        reject(cli, path, 'grant: cannot prove')


def check_rejections(cli, path):
    for stmt, error in (
        ('reserve len(self);', 'local count needs a word bound'),
        ('save min(len(self) + 1, k);', 'word operand needs a word bound'),
        ('trim min(len(first), k);', "cannot project 'first'"),
        ('commit(k + 1, select(1, 0, lost));', "unknown word 'lost'"),
        ('borrow result(k + 1) into k;', "duplicate word 'k'"),
        ('borrow grow(k + 1) then word v {} else { borrow discard(v + 1); };',
         "unknown word 'v'"),
        ('borrow grow(k + 1) then word v {} else {}; save v + 2;', "unknown word 'v'"),
        ('borrow result(k + 1, k + 2);', 'expects 1 word'),
        ('if 0 {} else { borrow result(1 + absent); }', "unknown word 'absent'"),
    ):
        fixture(path, CALLEES + f'own fn bad(array, word k) returns array {{ {stmt} }}')
        reject(cli, path, error)
    path.with_name('hidden.vlib').write_text('own fn hidden(array, word k) returns array {}')
    path.with_name('client.vlib').write_text(CALLEES + """
      own fn bad(array) returns array {
        borrow grow(1 + 1) then word v {} else { call contract hidden(1 + 2); };
      }
    """)
    fixture(path, 'use "hidden.vlib"; use "client.vlib";')
    reject(cli, path, "ownership function 'hidden' is not visible")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'client.v'
        check_frame(cli, path)
        check_edits(cli, path)
        check_loans(cli, path)
        check_prices(cli, path)
        check_rejections(cli, path)
    print('Owning expression operand checks passed.')


if __name__ == '__main__':
    main()
