#!/usr/bin/env -S python3 -B
"""Check actual work for cursor comparisons and cursor or batch initializers."""

from library_cases import array_source, cli_path, client_path
from loan import fixture
from selection_baseline import array_words, fields, trace_event
from shortlist import invoke, require


RANK = """
  fn rank(word x) returns word steps at_most 5 {
    if x == 0 { return 0; }
    return x + 1;
  }
"""

PROGRAM = RANK + """
  fn merge(mut array dst, array left, array right) steps infer {
    for x in left, y in right prefer rank(x) <= rank(y) as item {
      emit dst item;
    }
  }

  fn tally(mut array dst, array left, array right) steps infer {
    let sum = 0;
    for x in left, y in right prefer rank(x) <= rank(y) as item {
      set sum = sum + item;
    }
    commit dst(sum);
  }
"""


def receipt(lines, name, status, words, reserved, spent):
    event, ledger = trace_event(lines, f'call {name} -> {status} ')
    cost = fields(event)
    require(array_words(event) == words and cost['capacity'] == len(words), event)
    require((cost['reserved'], cost['spent'], cost['returned']) ==
            (reserved, spent, reserved - spent), event)
    require(fields(ledger)['work'] == spent + 1, ledger)


def check(cli, path, left, right, merged, probes, zeros, cells=11):
    body = '\n'.join(array_source('a', left) + array_source('b', right)) + """
      array dst; call merge(dst, a, b) else {}; drop dst;
      array empty; call tally(empty, a, b) else {}; drop empty;
      array report; push report 77; call tally(report, a, b) else {}; drop report;
      drop a; drop b;
    """
    # Two argument reads, two five-step ranks and the comparison cost 13.
    # Only a zero argument to rank saves two. A zero result can also be wrap.
    size = len(left) + len(right)
    budget = 13 * (size - 1) if left and right else 0
    for zero, discount in [('0', 2), ('0 + 0', 0)]:
        fixture(path, PROGRAM.replace('return 0;', f'return {zero};'), body,
                cells=cells, frames=1)
        lines = invoke(cli, 'trace', path).splitlines()
        work = 13 * probes - discount * zeros

        # Both loops reserve before comparing. A refused merge releases its
        # unused quote. A short commit can be quoted at two immediately.
        emit = 2 + 3 * size
        if merged is None:
            receipt(lines, 'merge(dst, a, b)', 'full', [], emit + budget, 2)
        else:
            receipt(lines, 'merge(dst, a, b)', 'ok', merged, emit + budget, emit + work)
        receipt(lines, 'tally(empty, a, b)', 'short', [], 2, 2)
        tally = 6 + 5 * size
        receipt(lines, 'tally(report, a, b)', 'ok', [sum(left + right) % (2**32)],
                tally + budget, tally + work)


INITIALIZERS = """
  fn append(mut array dst, word x) steps infer {
    try reserve dst else return;
    push dst x;
  }
  fn keep(mut array dst) steps infer {}
  fn visit(mut array dst, word x, word cap) steps infer {
    if len(dst) < cap { call append(dst, x); } else { call keep(dst); }
  }

  fn collect(mut array dst, array src, word t) steps infer {
    let bias = rank(t);
    if TEST == 1 { return; }
    for x in src { call append(dst, x + bias); }
  }
  fn capped(mut array dst, array src, word t, word cap) steps infer {
    let bias = rank(t);
    if TEST == 1 { return; }
    for x in src { call visit(dst, x + bias, cap); }
  }
  fn branched(mut array dst, array src, word t, word cap) steps infer {
    let bias = rank(t);
    if TEST == 1 { return; }
    for x in src {
      if len(dst) < cap { call append(dst, x + bias); } else { call keep(dst); }
    }
  }
  fn drain(mut array dst, array a, array b, word t) steps infer {
    let bias = rank(t);
    if TEST == 1 { return; }
    for x in a, y in b prefer x <= y as item { emit dst item + bias; }
  }
  fn report(mut array dst, array a, array b, word t) steps infer {
    let bias = rank(t);
    if TEST == 1 { return; }
    for x in a, y in b prefer x <= y as item { set bias = bias + item; }
    commit dst(bias);
  }
"""


def initializers(cli, path):
    # Public and private tests both fall through. A private test requires
    # initialization even when the subsequent commit finds a short report.
    calls = [('collect(dst, src, 0)', [1, 2]), ('capped(dst, src, 0, 1)', [1]),
             ('branched(dst, src, 0, 1)', [1]), ('drain(dst, src, src, 0)', [1, 1, 2, 2]),
             ('report(dst, src, src, 0)', [6])]
    for cells in (4, 8):
        fits = cells == 8
        body = 'array src; push src 1; push src 2;'
        for call, _ in calls:
            body += ' array dst;'
            if fits and call.startswith('report'):
                body += ' push dst 7;'
            body += f' call {call} else {{}}; drop dst;'
        body += ' drop src;'
        observed = {}
        for test in ('t', 'bias'):
            for zero in ('0', '0 + 0'):
                code = RANK.replace('return 0;', f'return {zero};') + INITIALIZERS.replace('TEST', test)
                fixture(path, code, body, cells=cells)
                lines = invoke(cli, 'trace', path).splitlines()
                for name, words in calls:
                    status = 'ok' if fits else ('short' if name.startswith('report') else 'full')
                    event, _ = trace_event(lines, f'call {name} -> {status} ')
                    require(array_words(event) == (words if fits else []), event)
                    cost = fields(event)
                    require(cost['spent'] + cost['returned'] == cost['reserved'], event)
                    observed[test, zero, name] = cost
        for name, _ in calls:
            short_commit = not fits and name.startswith('report')
            for test in ('t', 'bias'):
                paid, padded = observed[test, '0', name], observed[test, '0 + 0', name]
                # Only the public short commit bypasses initialization.
                skip = short_commit and test == 't'
                require(paid['reserved'] == padded['reserved'] and
                        padded['spent'] - paid['spent'] == (0 if skip else 2), (name, paid, padded))
                if not fits:
                    require(paid['spent'] == (3 if skip else 8), (name, paid))
            if fits:
                require(observed['t', '0', name]['spent'] == observed['bias', '0', name]['spent'], name)


if __name__ == '__main__':
    checker = cli_path(__doc__)
    with client_path() as client:
        # (0,0), (2,0), (2,1). The last item drains without a comparison.
        check(checker, client, [0, 2], [0, 1], [0, 0, 1, 2], 3, 3)
        check(checker, client, [0, 2], [0, 1], None, 3, 3, cells=10)
        check(checker, client, [0, 1], [4, 5], [0, 1, 4, 5], 2, 1)
        check(checker, client, [4294967295, 2], [0, 1], [4294967295, 0, 1, 2], 3, 2)
        check(checker, client, [0, 0], [], [0, 0], 0, 0)
        check(checker, client, [], [0, 0], [0, 0], 0, 0)
        initializers(checker, client)
    print('Cursor comparisons, skipped probes and frame charges matched.')
