#!/usr/bin/env -S python3 -B
"""Early returns share an upper price across replacement and three callers."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from loan import fixture, reject
from selection_baseline import fields, trace_event
from shortlist import invoke, require


PROVIDER = """
fn increment(word x) returns word steps at_most 5 {
  if x == 0 { return 0; }
  return x + 1;
}
"""

CLIENT = """
use "counter.vlib";

fn correct(mut array a) steps infer {
  for item in a { set item = increment(item); }
}

own fn record(array, word x) returns array
prove { grant <= 13, extra_cells <= 0, frames <= 1; } {
  word result = increment(x);
  commit(result);
  match { ok {} short {} }
}
"""


def check_replacement(cli, path):
    reference = path.with_name('reference.vlib')
    candidate = path.with_name('counter.vlib')
    reference.write_text(PROVIDER)
    # Equal ceilings. Only one implementation saves two ticks for zero.
    for zero, saving in [('0', 2), ('0 + 0', 0)]:
        candidate.write_text(PROVIDER.replace('return 0;', f'return {zero};'))
        invoke(cli, 'check', candidate, '--against', reference, 'increment')
        quote = invoke(cli, 'price', candidate, 'increment', 'auto', '5', '0')
        require('steps at_most 5 frames 0' in quote, quote)
        fixture(path, CLIENT, """
          word low = increment(0);
          set low = increment(low);
          if increment(low) == 0 { set low = 1; } else {};
          drop low;
          array a; push a 0; push a 7;
          call correct(a);
          let a = call record(a, 0);
          drop a;
        """)
        lines = invoke(cli, 'trace', path).splitlines()
        for start in ('word low value=0 ', 'set low value=0 ', 'if 0 == 0 -> true '):
            _, ledger = trace_event(lines, start)
            require(fields(ledger)['work'] == 7 - saving, ledger)
        edit, _ = trace_event(lines, 'call correct(a) -> ok ')
        own, _ = trace_event(lines, 'call record(a, 0) ')
        require('words=[0, 8]' in edit and fields(edit)['reserved'] == 17, edit)
        require(fields(own)['need'] == 13, own)
        for event, cost in [(edit, 17), (own, 13)]:
            require(fields(event)['spent'] == cost - saving and
                    fields(event)['returned'] == saving, event)

        # Seven covers binding. A private saving cannot fund the next drop.
        body = 'word w = increment(0); drop w;'
        fixture(path, CLIENT, body, steps=7)
        reject(cli, path, 'need 1 free steps, only 0 guaranteed')
        fixture(path, CLIENT, body, steps=8)
        end = invoke(cli, 'trace', path).splitlines()[-1]
        require(fields(end)['work'] == 8 - saving and fields(end)['free'] == saving, end)

    candidate.write_text(PROVIDER.replace('at_most 5', 'infer').replace('x + 1', 'x + 1 + 0'))
    msg = invoke(cli, 'check', candidate, '--against', reference, 'increment', accept=False)
    require('cannot prove 7 ≤ 5' in msg, msg)


def check_nested(cli, path):
    functions = PROVIDER + """
      fn again(word x) returns word steps infer {
        let previous = increment(x);
        if previous > 3 { return previous; } else { return increment(previous); }
      }
      fn twice(word x) returns word steps infer { return x + x; }
    """
    # A local and a nested argument are evaluated once. Select remains eager.
    fixture(path, functions, """
      word x = again(0);
      set x = again(1);
      set x = again(7);
      set x = twice(increment(0));
      set x = select(0, increment(0), increment(1));
      set x = increment(4294967295);
      set x = min(increment(1), 4294967296);
      set x = increment(7) / 4294967296;
      drop x;
    """)
    lines = invoke(cli, 'trace', path).splitlines()
    observed = [(fields(line)['value'], fields(line)['work']) for line in lines
                if line.startswith(('word x ', 'set x '))]
    # An increment call pays for one argument, a direct test, the chosen
    # expression and the return. Count each invocation, including both
    # operands of eager select. A pool binding adds one tick.
    def inc_cost(x):
        return 1 + 1 + (1 if x == 0 else 3) + 1

    def again(x):
        previous = x + 1 if x else 0
        value = previous if previous > 3 or not previous else previous + 1
        arm = 1 if previous > 3 else inc_cost(previous)
        return value, 1 + inc_cost(x) + 1 + 1 + arm + 1 + 1

    expected = [again(x) for x in (0, 1, 7)] + [
        (0, inc_cost(0) + 4 + 1),
        (2, 1 + inc_cost(0) + inc_cost(1) + 1 + 1),
        (0, inc_cost(2**32-1) + 1),
        (2, inc_cost(1) + 1 + 1 + 1),
        (0, inc_cost(7) + 1 + 1 + 1)]
    require(observed == expected, (expected, observed))
    ceiling = max(cost for _, cost in expected[:3]) - 2
    require(f'steps at_most {ceiling}' in invoke(cli, 'price', path, 'again', 'auto'), lines)


def check_owner_test(cli, path):
    fixture(path, PROVIDER + """
      own fn guarded(array, word x) returns array {
        if increment(x) {
          word next = increment(x);
          commit(next);
          match { ok {} short {} }
        } else {}
      }
    """, """
      array a; push a 3;
      let a = call guarded(a, 0);
      let a = call guarded(a, 1);
      drop a;
    """)
    lines = invoke(cli, 'trace', path).splitlines()
    skipped, _ = trace_event(lines, 'call guarded(a, 0) ')
    written, _ = trace_event(lines, 'call guarded(a, 1) ')
    require('need=8 spent=6 returned=2' in skipped, skipped)
    require('need=20 spent=20 returned=0' in written, written)
    require('words=[2]' in trace_event(lines, 'drop a ')[0], lines)


def check_rejections(cli, path):
    fixture(path, PROVIDER.replace('at_most 5', 'at_most 4'))
    reject(cli, path, 'cannot prove 5 ≤ 4')
    for body, error in [
        ('if x == 0 { return 0; }', 'fall through'),
        ('if x { return 1; } else { return 2; } return 3;', 'unreachable'),
        ('return 0; return x;', 'return must end its block'),
        ('if x { return; } return x;', 'expected a word'),
        ('if 0 { return unknown(x); } return 1;', 'unknown word function'),
        ('if 0 { return y; } return x;', "unknown word 'y'"),
        ('set x = 3; return x;', 'read-only word parameter'),
    ]:
        fixture(path, 'fn bad(word x) returns word steps infer { ' + body + ' }')
        reject(cli, path, error)


if __name__ == '__main__':
    with TemporaryDirectory() as folder:
        for check in (check_replacement, check_nested, check_owner_test, check_rejections):
            check(Path(sys.argv[1]), Path(folder) / 'client.v')
    print('Guarded word calls, replacement and settlement passed.')
