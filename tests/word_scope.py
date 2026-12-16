#!/usr/bin/env -S python3 -B
"""Check that state fields and standalone words compose with array traversal."""

import argparse
from pathlib import Path
import tempfile

from selection_baseline import array_words, fields, trace_event
from shortlist import MODES, ROOT, invoke, require


ADJUST = 'fn adjust(mut array dst, word value) returns word steps infer { return value + 7; }\n'


def word_forms(signature, bindings, body):
    members = '\n'.join(f'    {binding};' for binding in bindings)
    standalone = '\n'.join(f'  let {binding};' for binding in bindings).replace('memo.', '')
    return (f'{signature} {{\n  state memo {{\n{members}\n  }}{body}}}\n',
            f'{signature} {{\n{standalone}{body.replace("memo.", "")}}}\n')


def fixture(path, library, body, cells):
    path.write_text(f'''pool steps 512 cells {cells} slots 0 frames 2 {{
  use "{library.name}";
  draw 512;
{body}
}}
''')


def check_call(lines, signature, status, words, result, *, spent=None):
    event, ledger = trace_event(lines, f'call {signature} -> {status} ')
    dropped, _ = trace_event(lines, 'drop dst ')
    cost = fields(event)
    require(array_words(event) == array_words(dropped) == words, (event, dropped))
    require(cost.get('result') == result, event)
    require(cost['spent'] + cost['returned'] == cost['reserved'], event)
    require(fields(ledger)['work'] == cost['spent'] + 1, ledger)
    if spent is not None:
        require(cost['spent'] == spent, event)
    return cost['spent']


def check_limited(cli, path, library):
    for array, traversal, partial, stopped, result in (
        ('reverse', 'reverse', [11, 22, 30, 40], [11, 22, 33, 40], 36),
        ('limit', 'reverse limit', [10, 20, 32, 41], [10, 23, 32, 41], 26),
    ):
        signature = f'fn scan(mut array {array}, word count) returns word steps infer'
        definitions = word_forms(signature, ('n = count', 'visits = 0'), f'''
  for item in {traversal} limit memo.n {{
    set memo.n = 0;
    set memo.visits = memo.visits + 1;
    set item = item + memo.visits;
    if memo.visits == 3 {{ return memo.visits + item; }}
  }}
  call adjust({array}, memo.visits) into memo.n;
  if memo.visits == 0 {{ return memo.n; }}
  return memo.n + memo.visits;
''')
        for count, expected, value in ((0, [10, 20, 30, 40], 7), (2, partial, 11),
                                       (4294967295, stopped, result)):
            call = f'scan(dst, {count})'
            fixture(path, library, f'''
  array dst; push dst 10; push dst 20; push dst 30; push dst 40;
  call {call};
  drop dst;
''', cells=7)
            traces = []
            for definition in definitions:
                library.write_text(ADJUST + definition)
                lines = invoke(cli, 'trace', path).splitlines()
                check_call(lines, call, 'ok', expected, value)
                traces.append(lines)
            require(traces[0] == traces[1], (traversal, count, traces))


def check_stream(cli, path, library):
    definitions = word_forms(
        'fn collect(mut array dst, array src, word first, word second) returns word steps infer',
        ('adjusted = first - 1', 'spare = second - memo.adjusted', 'total = second'), '''
  if memo.adjusted == 0 { return memo.spare + 10; }
  if memo.spare == 0 { return memo.total + 20; }
  for item in src {
    set memo.total = memo.total + 1;
    emit dst item + memo.adjusted;
  }
  emit dst memo.spare;
  return memo.total;
''')
    # Seven cells hold both initial arrays and leave no room for growth.
    # The two successful early exits pay ten initialization steps each.
    for first, second, cells, status, expected, value, spent in (
        (1, 4, 7, 'ok', [9], 14, 15),
        (2, 1, 7, 'ok', [9], 21, 16),
        (3, 4, 7, 'full', [9], None, None),
        (3, 4, 24, 'ok', [9, 4, 7, 10, 15, 2], 8, None),
    ):
        call = f'collect(dst, src, {first}, {second})'
        fixture(path, library, f'''
  array src; push src 2; push src 5; push src 8; push src 13;
  array dst; push dst 9;
  call {call} else {{}};
  drop dst; drop src;
''', cells=cells)
        traces = []
        for definition in definitions:
            library.write_text(definition)
            lines = invoke(cli, 'trace', path).splitlines()
            charge = check_call(lines, call, status, expected, value, spent=spent)
            source, _ = trace_event(lines, 'drop src ')
            require(array_words(source) == [2, 5, 8, 13], source)
            traces.append(lines)
        require(traces[0] == traces[1], (cells, call, traces))
        # The same guards on public inputs may get a different reservation.
        # Planning, refusal and writing must charge the same work either way.
        public = definitions[1].replace('if adjusted == 0', 'if first == 1').replace(
            'if spare == 0', f'if second == {first - 1}')
        library.write_text(public)
        check_call(invoke(cli, 'trace', path).splitlines(), call, status, expected, value, spent=charge)

    quotes = []
    for definition in definitions:
        library.write_text(definition)
        quotes.append([fields(invoke(cli, 'quote', library, 'collect', mode, '1', '1', '4', *args))
                       for mode in MODES
                       for args in ((), ('--words', '1', '4'), ('--words', '3', '4'))])
    require(quotes[0] == quotes[1], quotes)


def check_guarded_calls(cli, path, library):
    program = '''
fn append(mut array out, word x) steps infer {
  try reserve out else return;
  push out x;
}
fn collect(mut array out, array src, word n) steps infer {
  state memo { skip = n; }
  if memo.skip == 0 { return; }
  for x in src { call append(out, x); }
}
fn report(mut array out, array left, array right, word n) steps infer {
  let skip = n;
  if skip == 0 { return; }
  for x in left, y in right prefer x <= y as chosen {}
  commit out(n);
}
'''
    library.write_text(program)
    fixture(path, library, '''
  array dst; array src; push src 23;
  call report(dst, src, src, 0) else {};
  call report(dst, src, src, 1) else {};
  call collect(dst, src, 0) else {};
  call collect(dst, src, 1) else {};
  call report(dst, src, src, 2) else {};
  drop dst; drop src;
''', cells=10)
    lines = invoke(cli, 'trace', path).splitlines()
    checked = invoke(cli, 'check', path)
    require('may skip commit of first 1 of out' in checked, checked)
    require('commit first 1 of out on short unchanged' not in checked, checked)
    for call, words, charge in (
        ('report(dst, src, src, 0) -> ok', [], 4),
        ('report(dst, src, src, 1) -> short', [], 5),
        ('collect(dst, src, 0) -> ok', [], 4),
        ('collect(dst, src, 1) -> ok', [23], 10),
        ('report(dst, src, src, 2) -> ok', [2], 12),
    ):
        event, _ = trace_event(lines, f'call {call} ')
        require(array_words(event) == words and fields(event)['spent'] == charge, event)

    # A successful early exit need not have written the required report.
    library.write_text(program + '''
own fn pack(array, (array, array)) returns commit { borrow report(0); }
''')
    error = invoke(cli, 'check', library, accept=False)
    require('unguarded two-reader cursor' in error and 'An early return can skip the write' in error, error)


def check_public_contract(cli, library):
    program = '''
fn append(mut array out, word x) steps infer { try reserve out else return; push out x; }
fn keep(mut array out, word x) steps infer {}
fn collect(mut array out, array src, word cap) steps infer {
  let skip = cap;
  if skip == 0 { return; }
  for x in src {
    if len(out) < cap { call append(out, x); } else { call keep(out, x); }
  }
}
'''
    contract = '''
contract fn capped(mut array out, array src, word cap)
  steps at_most 100*n + 100 frames 2 append capped cap on full steps at_most 10 = collect;
'''
    # A private copy can guide execution. The public cap and its zero
    # guard must still refer to the same incoming parameter for this proof.
    library.write_text(program)
    invoke(cli, 'check', library)
    library.write_text(program.replace('if skip', 'if cap') + contract)
    invoke(cli, 'check', library)
    for source, reason in (
        (program + contract, 'does not have the declared capped growth'),
        (program.replace('len(out) < cap', 'len(out) < skip'), 'word parameter for the growth limit'),
        (program.replace('cap) steps infer', 'cap) steps at_most 0'), 'cannot prove'),
    ):
        library.write_text(source)
        error = invoke(cli, 'check', library, accept=False)
        require(reason in error, error)


def check_rejections(cli, library):
    # A shared prefix is fine. Only the whole group name hides memo.n.
    library.write_text('''fn keep(mut array dst, word me) steps infer {
  state memo { n = me; }
  if index mem = 0 in dst { store dst[mem] memo.n; }
}
''')
    invoke(cli, 'check', library)
    for inputs, body, expected in (
        ('', 'for memo in dst {}', ("loop item 'memo'", 'shadows')),
        ('', 'partition memo in dst while memo < 1 into memo.n;',
         ("search item 'memo'", 'shadows')),
        (', array src', 'for memo in src { emit dst memo.n; }', ("loop item 'memo'", 'shadows')),
        ('', 'for memo in 0 .. len(dst) {}', ("index cursor 'memo'", 'shadows')),
        ('', 'if index memo = 0 in dst {}', ("index cursor 'memo'", 'shadows')),
        ('', 'for item in dst limit memo.missing {}', ('unknown', 'memo.missing')),
        ('', 'set memo.missing = 0;', ('unknown', 'memo.missing')),
        (', array src', 'if memo.missing == 0 { return; } emit dst memo.n;',
         ('unknown', 'memo.missing')),
    ):
        library.write_text(f'fn bad(mut array dst{inputs}) steps infer {{\n'
                           f'  state memo {{ n = 1; }}\n  {body}\n}}\n')
        error = invoke(cli, 'check', library, accept=False)
        require(all(fragment in error for fragment in expected), (body, expected, error))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        path, library = folder / 'client.v', folder / 'scope.vlib'
        check_limited(cli, path, library)
        check_stream(cli, path, library)
        check_guarded_calls(cli, path, library)
        check_public_contract(cli, library)
        check_rejections(cli, library)
    print('Word scope checks passed.')


if __name__ == '__main__':
    main()
