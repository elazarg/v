#!/usr/bin/env -S python3 -B
"""Vary a helper's work without changing its value or published price."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from loan import fixture, reject
from selection_baseline import fields, trace_event
from shortlist import invoke, require


PROGRAM = """
fn clean(word x) returns word steps at_most 5 {
  if x == 0 { return 0; }
  return x + 1;
}
fn readValue(mut array a, word x) returns word steps infer {
  return clean(x);
}
fn firstValue(mut array a) returns word steps infer {
  for item in a { return clean(item); }
  return clean(0);
}
fn guarded(mut array a, word x) returns word steps infer {
  if x == 0 { return clean(x); }
  return x;
}
fn patch(mut array a, word x) steps infer {
  if index slot = 0 in a { store a[slot] clean(x); }
}
fn sweep(mut array a, word x) steps infer {
  for i in 0 .. len(a) { store a[i] clean(x); }
}
own fn record(array, word x) returns array {
  commit(x);
  match { ok {} short {} }
}
"""

SITES = """
  array a;
  push a clean(0);
  push a clean(4);
  word w = clean(0);
  call firstValue(a);
  call readValue(a, word clean(0));
  call guarded(a, 0);
  call patch(a, 0);
  call sweep(a, 0);
  let a = call record(a, word clean(0));
  drop w;
  drop a;
"""


def check_sites(cli, path):
    reference = path.with_name('reference.vlib')
    candidate = path.with_name('sites.vlib')
    reference.write_text(PROGRAM)
    for zero, saving in [('0', 2), ('0 + 0', 0)]:
        candidate.write_text(PROGRAM.replace('return 0;', f'return {zero};'))
        invoke(cli, 'check', candidate, '--against', reference, 'clean')
        fixture(path, 'use "sites.vlib";', SITES)
        lines = invoke(cli, 'trace', path).splitlines()
        for prefix, price, hits in [
            ('push a 0 ', 8, 1), ('push a 5 ', 9, 0), ('word w ', 7, 1),
            ('call firstValue(', 10, 1), ('call readValue(', 14, 2),
            ('call guarded(', 9, 1), ('call patch(', 11, 1),
            ('call sweep(', 24, 2), ('call record(', 12, 1),
        ]:
            event, ledger = trace_event(lines, prefix)
            require(fields(ledger)['work'] == price - hits * saving, (event, ledger))
        require('words=[0, 0]' in trace_event(lines, 'drop a ')[0], lines)
        end = fields(lines[-1])
        require(end['work'] == 107 - 10 * saving and end['free'] + end['work'] == 512, end)
        report = invoke(cli, 'explore', path)
        require(f'call readValue need=14 spent={14-2*saving} returned={2*saving}' in report, report)


def check_gate(cli, path):
    # The callee and its argument each save two. Only the callee's two
    # can pay for the following burn and drop.
    body = 'array a; call readValue(a, word clean(0)); burn 1; drop a;'
    fixture(path, PROGRAM, body, steps=15, cells=1, frames=1)
    lines = invoke(cli, 'trace', path).splitlines()
    detail, _ = trace_event(lines, 'call readValue(')
    require('reserved=7 spent=5 returned=2' in detail and
            'reads=6 read_spent=4 read_returned=2' in detail, detail)
    require('free=2 work=12 burned=1' in lines[-1], lines)
    fixture(path, PROGRAM, body.replace('burn 1', 'burn 2'), steps=15)
    reject(cli, path, 'need 1 free steps, only 0 guaranteed')
    fixture(path, PROGRAM, body, steps=14)
    reject(cli, path, 'need 14 free steps, only 13 guaranteed')
    fixture(path, PROGRAM, body, steps=5)
    reject(cli, path, 'need 6 free steps, only 4 guaranteed')


def check_frames(cli, path):
    nested = """
fn identity(mut array a, word x) returns word steps infer { return x; }
fn localValue(mut array a, word x) returns word steps infer {
  let z = clean(x);
  return z;
}
fn delegated(mut array a, word x) returns word steps infer {
  return call identity(a, clean(x));
}
fn continued(mut array a, word x) returns word steps infer {
  call identity(a, clean(x)) into x;
  return x;
}
fn append(mut array a, word x) returns word steps infer {
  try reserve a else return;
  push a x;
  return x;
}
fn attempt(mut array a, word x) returns word steps infer {
  let z = clean(x);
  try call append(a, clean(z)) into z else return;
  return z;
}
fn delegateAppend(mut array a, word x) returns word steps infer {
  return call append(a, clean(x));
}
"""
    calls = """
      array a;
      call localValue(a, 0);
      call delegated(a, 0);
      call continued(a, 0);
      call attempt(a, 0) else {};
      call delegateAppend(a, 0) else {};
      drop a;
    """
    for cells, status in [(1, 'full'), (5, 'ok')]:
        for zero, saving in [('0', 2), ('0 + 0', 0)]:
            fixture(path, PROGRAM.replace('return 0;', f'return {zero};') + nested,
                    calls, cells=cells, frames=2)
            lines = invoke(cli, 'trace', path).splitlines()
            for name, full_price, hits in [
                ('localValue', 9, 1), ('delegated', 10, 1), ('continued', 12, 1),
                ('attempt', 17 if cells == 1 else 21, 2),
                ('delegateAppend', 10 if cells == 1 else 13, 1),
            ]:
                exit_name = status if name in ('attempt', 'delegateAppend') else 'ok'
                event, _ = trace_event(lines, f'call {name}(a, 0) -> {exit_name} ')
                require(fields(event)['spent'] == full_price - hits * saving, event)
            words = '[]' if cells == 1 else '[0, 0]'
            require('words=' + words in trace_event(lines, 'drop a ')[0], lines)


def check_counts(cli, path):
    fixture(path, PROGRAM + """
      fn mix(mut array a, word x, word y) returns word steps infer { return x + y; }
      fn probe(mut array a, word x) steps infer {
        if index slot = clean(x) in a {
          if clean(x) == 0 { store a[slot] clean(x); }
        }
      }
    """, """
      queue q; push q 4294967296; push q clean(0); drop q;
      array a; push a 7;
      call probe(a, 0);
      call probe(a, 1);
      call mix(a, word clean(0), word clean(4294967295));
      drop a;
    """)
    lines = invoke(cli, 'trace', path).splitlines()
    for prefix, work in [('push q 4294967296 ', 1), ('push q 0 ', 5),
                         ('call probe(a, 0)', 19), ('call probe(a, 1)', 8),
                         ('call mix(a, 0, 0)', 15)]:
        event, ledger = trace_event(lines, prefix)
        require(fields(ledger)['work'] == work, (event, ledger))
    require('words=[0]' in trace_event(lines, 'drop a ')[0], lines)
    mix, _ = trace_event(lines, 'call mix(')
    require('reads=12 read_spent=10 read_returned=2' in mix, mix)
    fixture(path, PROGRAM, 'array a; call readValue(a, word clean(4294967296)); drop a;')
    reject(cli, path, 'word operand 4294967296 exceeds 4294967295')
    # Keep count narrowing intact even if one operand takes a short path.
    fixture(path, PROGRAM, '''
      queue q;
      push q min(4294967296, clean(0));
      push q clean(0) / 4294967296;
      drop q;
    ''')
    trace = invoke(cli, 'trace', path)
    require(trace.count('push q 0 reads=8 | work=9 ') == 2, trace)


if __name__ == '__main__':
    with TemporaryDirectory() as folder:
        for check in (check_sites, check_gate, check_frames, check_counts):
            check(Path(sys.argv[1]), Path(folder) / 'sites.v')
    print('Expression work and admission boundaries passed.')
