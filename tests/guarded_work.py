#!/usr/bin/env -S python3 -B
"""Predict work by counting the zero arguments that actually reach remaining."""

from library_cases import client_path, cli_path
from loan import fixture
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, invoke, require


TIMERS = (LIBRARY / 'guarded-work.v').read_text()
ZERO = 'return 0;'


def padded(source):
    require(source.count(ZERO) == 1, source)
    return source.replace(ZERO, 'return 0 + 0;')


def timers(cli, path):
    # "explore" includes dispatch in each call. "trace" lists it separately.
    for source, saving in [(TIMERS, 2), (padded(TIMERS), 0)]:
        path.write_text(source)
        for cells, peak, total in [(5, 4, 56), (6, 6, 76), (7, 7, 95)]:
            stream, batch = cells >= 7, cells >= 6
            report = invoke(cli, 'explore', path, '--cells', str(cells))
            calls = [
                ('streamTimers', stream, 43, 39 if stream else 20, 1 + stream),
                ('batchTimers', batch, 23, 23 if batch else 3, int(batch)),
                ('markRunning', True, 22, 22, 1),
            ]
            for name, ok, need, work, hits in calls:
                spent = work - saving * hits
                status = '' if ok else ' full'
                require(f'call {name}{status} need={need} spent={spent} returned={need-spent}'
                        in report, report)
            used = total - saving * (2 + stream + batch)
            require(f'work={used} peak cells={peak} slots=0 frames=2' in report, report)
            for name, output in [('streamed', [0, 3] if stream else []),
                                 ('batched', [0, 3] if batch else []), ('timers', [0, 1])]:
                n = len(output)
                require(f'drop {name} length={n} capacity={n} words={output}' in report, report)


HELPER = '''
  fn remaining(word t) returns word steps at_most 5 {
    if t == 0 { return 0; }
    return t - 1;
  }
'''


def compare(cli, path, functions, body, cells, name, status, words, hits):
    """Check the change in charge independently of dispatch or a padded grant."""
    receipts = []
    for helper in (HELPER, padded(HELPER)):
        fixture(path, helper + functions, body, cells=cells)
        lines = invoke(cli, 'trace', path).splitlines()
        event, _ = trace_event(lines, f'call {name}(')
        require(f' -> {status} ' in event and array_words(event) == words, event)
        detail = fields(event)
        require(detail['spent'] + detail['returned'] == detail['reserved'], event)
        receipts.append(detail)
    short, long = receipts
    require(short['reserved'] == long['reserved'] and
            short['capacity'] == long['capacity'] and
            long['spent'] - short['spent'] == 2 * hits, (name, cells, hits, receipts))


def visits(cli, path):
    # The limit stays in its original parameter. Eager argument evaluation
    # also charges the second visit, whose full arm ignores the argument.
    body = '''
      array src; push src 0; push src 0; array dst;
      call collect(dst, src, 1) else {};
      drop dst; drop src;
    '''
    for price in ('infer', 'at_most 2*n + 32'):
        functions = '''
          fn append(mut array a, word x) steps infer {
            try reserve a else return;
            push a x;
          }
          fn ignore(mut array a) steps infer {}
          fn visit(mut array a, word v, word cap) steps PRICE {
            if len(a) < cap { call append(a, v); } else { call ignore(a); }
          }
          fn collect(mut array a, array src, word cap) steps infer {
            for x in src { call visit(a, remaining(x), cap); }
          }
        '''.replace('PRICE', price)
        compare(cli, path, functions, body, 5, 'collect', 'ok', [0], 2)
        compare(cli, path, functions, body, 4, 'collect', 'full', [], 0)


def passes(cli, path):
    body = 'array src; push src 0; array dst; call copy(dst, src) else {}; drop dst; drop src;'
    functions = '''
      fn copy(mut array dst, array src) steps infer {
        let v = 4;
        for x in src { set v = remaining(x); }
        emit dst remaining(v);
      }
    '''
    # Both the assignment and final emit run once per pass.
    compare(cli, path, functions, body, 3, 'copy', 'full', [], 2)
    compare(cli, path, functions, body, 4, 'copy', 'ok', [0], 4)

    functions = '''
      fn copy(mut array dst, array src, array other) steps infer {
        for x in src, y in other prefer x <= y as t { emit dst remaining(t); }
      }
    '''
    # A prepared cursor writes only once per item in the two aliased readers.
    body = body.replace('copy(dst, src)', 'copy(dst, src, src)')
    compare(cli, path, functions, body, 5, 'copy', 'ok', [0, 0], 2)


def initializers(cli, path):
    body = '''
      array src; push src 7; array dst;
      call copy(dst, src, 0) else {};
      drop dst; drop src;
    '''
    for guard in ('', 'if saved == 9 { return; }', 'if saved == 0 { return; }'):
        functions = '''
          fn copy(mut array dst, array src, word t) steps infer {
            let saved = remaining(t);
            GUARD
            for x in src { emit dst x + saved; }
          }
        '''.replace('GUARD', guard)
        if '== 0' in guard:
            # A private test needs the initialized frame even on a hit.
            compare(cli, path, functions, body, 3, 'copy', 'ok', [], 1)
        else:
            # Plan once. Repeat initialization only for a funded write.
            compare(cli, path, functions, body, 3, 'copy', 'full', [], 1)
            compare(cli, path, functions, body, 4, 'copy', 'ok', [7], 2)


def guards(cli, path):
    # A zero-valued helper selects the same arm with or without a reader.
    # Both bodies must preserve the slot and charge the condition once.
    for params, setup, args, cleanup in [
        ('', '', '', ''),
        (', array src', 'array src;', ', src', 'drop src;'),
    ]:
        functions = '''
          fn fixed(mut array dstPARAMS, word x) steps infer {
            if remaining(x) {
              if index i = 0 in dst { store dst[i] 7; }
            } else {
              if index i = 0 in dst { store dst[i] 8; }
            }
          }
        '''.replace('PARAMS', params)
        for x, expected, hits in [(0, 8, 1), (1, 8, 0), (2, 7, 0)]:
            body = f'{setup} array dst; push dst 3; call fixed(dst{args}, {x}); drop dst; {cleanup}'
            compare(cli, path, functions, body, 3, 'fixed', 'ok', [expected], hits)

    functions = '''
      fn write(mut array dst, word x) steps infer {
        if remaining(x) == 0 { return; }
        try reserve dst else return;
        push dst remaining(0);
      }
    '''
    for x, cells, status, words, hits in [(0, 1, 'ok', [], 1), (4, 1, 'full', [], 0),
                                         (4, 2, 'ok', [0], 1)]:
        body = f'array dst; call write(dst, {x}) else {{}}; drop dst;'
        compare(cli, path, functions, body, cells, 'write', status, words, hits)


if __name__ == '__main__':
    checker = cli_path(__doc__)
    with client_path() as client:
        for check in (timers, visits, passes, initializers, guards):
            check(checker, client)
    print('Guarded work matched the predicted passes, visits and exits.')
