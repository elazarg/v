#!/usr/bin/env -S python3 -B
"""Check live word delivery, skipped paths, and in-place cursor commits."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


CALLEES = """
  fn identity(mut array dst, word value) returns word steps infer { return value; }
  fn consume(mut array dst) steps infer {}
"""
TALLY = """
  fn tally(mut array dst, array left, array right, word limit, word bias) steps infer {
    let count = 0;
    let sum = bias;
    for x in left, y in right prefer x <= y as item {
      set count = count + (item >= limit);
      set sum = sum + select(item >= limit, item, 0);
    }
    commit dst(count, sum);
  }
"""


def fixture(path, body, functions=CALLEES, cells=10):
    path.write_text(f'pool steps 256 cells {cells} slots 0 frames 1 {{\n'
                    f'{functions}\n  draw 256;\n{body}\n}}\n')


def check_commit(cli, path, short):
    fixture(path, f"""
  array dst;
  push dst 99;
  push dst 0;
  push dst 98;
  {'pop dst; pop dst;' if short else ''}
  array word;
  push word 4294967295;
  array right;
  push right 1;
  word limit = min(4294967295, (8589934590 / 2));
  call tally(dst, word, right, word limit, 4294967295) then {{
    if limit == 4294967295 {{ set limit = 0; }} else {{ set limit = 1; }};
  }} else {{ set limit = 2; }};
  drop limit;
  drop dst;
  drop right;
  drop word;
""", TALLY)
    require('peak cells=10' in invoke(cli, 'check', path), 'incorrect peak cells')
    lines = invoke(cli, 'trace', path).splitlines()
    call, ledger = trace_event(lines, 'call tally(dst, word, right, 4294967295, 4294967295) -> ')
    status = call.split(' -> ', 1)[1].split()[0]
    require(status == ('short' if short else 'ok'), call)
    expected = [99] if short else [1, 4294967294, 98]
    require(array_words(call) == expected and fields(call)['capacity'] == 4, call)
    require(fields(call)['reads'] == 1 and fields(ledger)['work'] == fields(call)['spent'] + 2,
            f'{call} | {ledger}')
    require(fields(ledger)['cells'] == 10 and 'during=' not in ledger, ledger)
    if short:
        require(fields(call)['spent'] == fields(call)['reserved'] == 2, call)
    binding, receipt = trace_event(lines, 'word limit ')
    require(fields(binding)['value'] == 4294967295 and fields(receipt)['work'] == 6, binding)
    assignment, receipt = trace_event(lines, 'set limit ')
    require(fields(assignment)['value'] == (2 if short else 0) and fields(receipt)['work'] == 2,
            assignment)
    dropped, _ = trace_event(lines, 'drop dst ')
    require(array_words(dropped) == expected and fields(dropped)['capacity'] == 4, dropped)


def check_delivery(cli, path):
    grow = """
  fn append(mut array dst, word value) returns word steps infer {
    try reserve dst else return;
    push dst value;
    return value;
  }
"""
    body = """
  array dst;
  word arg = 7;
  call append(dst, word arg) then word receipt {
    move receipt saved;
    drop saved;
  } else {
    set arg = 0;
  };
  drop arg;
  drop dst;
"""
    # Two cells prevent growth. The same argument is live in the fallback.
    fixture(path, body, grow, cells=2)
    lines = invoke(cli, 'trace', path).splitlines()
    trace_event(lines, 'call append(dst, 7) -> full ')
    trace_event(lines, 'drop arg value=0 ')
    require(not any(line.startswith('word receipt ') for line in lines), lines)
    # Evaluate before taking the loan. The refusal still pays for all
    # three nodes and the old value remains available to the fallback.
    computed = body.replace('word arg)', 'word arg + len(dst))').replace('set arg = 0;', 'set arg = arg + 1;')
    fixture(path, computed, grow, cells=2)
    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, 'call append(dst, 7) -> full ')
    require(fields(event)['reads'] == 3 and fields(ledger)['work'] == fields(event)['spent'] + 4, event)
    trace_event(lines, 'drop arg value=8 ')
    # Three cells admit growth but cannot hold the result. The fallback
    # must never receive control after the successful append.
    fixture(path, body, grow, cells=3)
    for command in ('check', 'trace'):
        error = invoke(cli, command, path, accept=False)
        require('need 4 cells, capacity 3' in error, error)
    fixture(path, body, grow, cells=4)
    lines = invoke(cli, 'trace', path).splitlines()
    trace_event(lines, 'drop saved value=7 ')
    trace_event(lines, 'drop arg value=7 ')
    dropped, _ = trace_event(lines, 'drop dst ')
    require(array_words(dropped) == [7], dropped)


def check_reservation(cli, path):
    # A refused loan must fit before the caller draws the cleanup budget.
    # Two headers, one binding, one read, one invocation and a two-step refusal.
    fixture(path, """
  array report;
  array source;
  word threshold = 1;
  call tally(report, source, source, word threshold, 0) then {
    drop missing;
  } else {
    draw 3;
    drop threshold;
    drop source;
    drop report;
  };
""", TALLY, cells=3)
    source = path.read_text().replace('draw 256;', 'draw 8;')
    path.write_text(source)
    checked = invoke(cli, 'check', path)
    require('commit first 2 of dst on short unchanged' in checked and
            'if len(dst) < 2 then 2 else' in checked and 'pool work<=11 ' in checked, checked)
    trace = invoke(cli, 'trace', path)
    require('short reserved=2 spent=2 returned=0' in trace and 'free=0 work=11' in trace, trace)
    path.write_text(source.replace('draw 8;', 'draw 7;'))
    error = invoke(cli, 'check', path, accept=False)
    require('need 4 free steps, only 3 guaranteed' in error, error)

    # Quotes use initialized lengths, including when both readers are huge.
    for padded in (False, True):
        path.write_text(source.replace('steps infer', 'steps at_most 100*n + 100').replace(
            'draw 8;', 'draw 128;') if padded else source)
        for mode in ('direct', 'inline', 'direct-all', 'inline-all'):
            quote = invoke(cli, 'quote', path, 'tally', mode, '1', '4', '999', '999')
            expected = 200000 if padded and mode.startswith('direct') else 2
            require(fields(quote)['reserved'] == expected, quote)


def reject(cli, path, body, error, functions=CALLEES):
    fixture(path, body, functions)
    for command in ('check', 'trace'):
        actual = invoke(cli, command, path, accept=False)
        require(error in actual, f'{command} expected {error!r}, got {actual.strip()!r}')


def check_rejections(cli, path):
    for invalid, error in (
        ('spawn job missing(0, 0);', "unknown function 'missing'"),
        ('call missing(dst, word result);', "unknown array function 'missing'"),
        ('call identity(dst, word result, 0);', 'expects 1 word arguments, got 2'),
        ('call consume(dst) then word unexpected;', "'consume' does not return a word"),
    ):
        reject(cli, path, f"""
  array dst;
  call identity(dst, 1) then word result {{
    if result == 0 {{ {invalid} }} else {{}};
  }};
""", error)

    for body, error in (
        ('array dst; call identity(dst, word missing);', "no live handle 'missing'"),
        ('array dst; call identity(dst, word dst);', "'dst' is not a word"),
        ('array dst; set dst = 1;', "'dst' is not a word"),
        ('word x = 1; drop x; set x = 2;', "no live handle 'x'"),
        ('word x = 1; word x = 2;', "handle 'x' is already live"),
        ('array dst; word x = 1; call identity(dst, 2) then word x;',
         "handle 'x' is already live"),
        ('word x = 4294967296 / 0;', 'word operand 4294967296 exceeds 4294967295'),
        ('word x = 4294967296;', 'pool expression 4294967296 exceeds 4294967295'),
        ('array dst; call identity(dst, 4294967296);', 'word literal 4294967296 exceeds 4294967295'),
    ):
        reject(cli, path, body, error)

    for definition, error in (
        (TALLY.replace('commit dst(', 'commit left('), "'left' is not the borrowed array 'dst'"),
        (TALLY.replace('set count = count + (item >= limit);', 'emit dst item;'),
         'a cursor with commit cannot emit'),
        (TALLY.replace('commit dst(count, sum);', 'commit dst();'), "found ')'"),
    ):
        reject(cli, path, '', error, definition)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    lines = invoke(cli, 'trace', LIBRARY / 'tally.v').splitlines()
    report, _ = trace_event(lines, 'drop report ')
    require(array_words(report) == [4, 25, 9001], report)
    trace_event(lines, 'word minimum value=4 ')
    trace_event(lines, 'pop announcements -> 4 ')
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'word-flow.v'
        for short in (False, True):
            check_commit(cli, path, short)
        check_delivery(cli, path)
        check_reservation(cli, path)
        check_rejections(cli, path)
    print('Word flow checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
