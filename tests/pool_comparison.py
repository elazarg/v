#!/usr/bin/env -S python3 -B
"""Compare two admitted clients without using formatted trace text as an oracle."""

from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from loan import fixture
from shortlist import ROOT, invoke, require


def comparisons(cli, tmp):
    left, right = tmp / 'left.v', tmp / 'right.v'

    def mismatch(expected):
        # Each input must pass admission separately. A parser error in a
        # deliberately changed provider is never a successful control.
        for path in (left, right):
            invoke(cli, 'check', path)
        message = invoke(cli, 'compare', left, right, accept=False)
        require('event ' in message and expected in message, message)
        return message

    example = ROOT / 'examples/exact-words'
    for path, provider in ((left, 'reference'), (right, 'compact')):
        directory = tmp / provider
        directory.mkdir()
        (directory / 'reference.vlib').write_text((example / f'{provider}.vlib').read_text())
        (directory / 'scan.vlib').write_text((example / 'scan.vlib').read_text())
        fixture(path, f'use "{provider}/scan.vlib";', '''
            array a; array answers; push a 8; push a 0; push a 3;
            call accumulate(a, 4294967295) then push answers;
            read answers 0; pop answers; drop answers; drop a;
        ''')
    report = invoke(cli, 'compare', left, right)
    require('same data' in report and 'closed executions' in report, report)
    spent = [int(n) for n in re.findall(r'spent=(\d+)', report)]
    require(len(spent) == 2 and spent[0] > spent[1], report)

    # Unobservably different syntax is fine. A transient change before a
    # write, even to a handle that later disappears, must be detected.
    for path, value in ((left, '3'), (right, '1 + 2')):
        fixture(path, '', f'array a; push a {value}; write a 0 9; drop a;')
    invoke(cli, 'compare', left, right)
    fixture(right, '', 'array a; push a 4; write a 0 9; drop a;')
    message = mismatch("handle 'a' word[0] 3 vs 4")
    require('event 3' in message, message)

    for path, n in ((left, 1), (right, 2)):
        fixture(path, '', f'queue q; push q {n}; pop q; drop q;')
    mismatch('queue contents')
    for path, n in ((left, 0), (right, 1)):
        fixture(path, '', f'if {n} == 1 {{ array a; drop a; }} else {{ array a; drop a; }};')
    mismatch('result')
    for path, n in ((left, 0), (right, 1)):
        fixture(path, f'fn readout(mut array a) returns word steps infer {{ return {n}; }}',
                'array a; array out; call readout(a) then push out; drop out; drop a;')
    require('call readout' in mismatch('result'), 'difference only noticed at delivery')

    # Dispatch retires the job. Its scalar result has no live name.
    for path, stmt in ((left, 'inc'), (right, 'dec')):
        path.write_text(f'''
          fn work(n) steps exact 1 {{ {stmt}; }}
          pool steps 20 cells 0 slots 1 frames 0 {{
            draw 20; spawn job work(0, 4); grant job 1; dispatch job;
          }}
        ''')
    require('dispatch job' in mismatch('scalar'), 'dispatch result lost')

    # The same data and grant can hide a different active constructor.
    for path, tag in ((left, 'Done'), (right, 'Retry')):
        fixture(path, f'''
          exits Answer {{ Done(array); Retry(array); }}
          own fn classify(array) returns Answer {{ wrap Answer.{tag}; }}
          own fn close(Answer) returns array {{ match {{ Done {{}} Retry {{}} }} }}
        ''', '''array a; let ticket = call classify(a);
                let a = call close(ticket); drop a;''')
    mismatch('different exit')
    # Both runs fit the same existing allocation. Opening the ticket
    # should expose a changed obligation before cancellation erases it.
    (tmp / 'tickets.vlib').write_text((ROOT / 'examples/library/tickets.vlib').read_text())
    for path, n in ((left, 0), (right, 1)):
        fixture(path, '''use "tickets.vlib";
          own fn close(Attempt) returns array {
            match { Ready { call abort(); } Refused {} }
          }''', f'''array a; push a 3; pop a;
                   let ticket = call begin(a, {n});
                   let a = call close(ticket); drop a;''')
    mismatch('reserved count')
    for path, cells in ((left, 1), (right, 3)):
        fixture(path, '''fn grow(mut array a) steps infer {
            try reserve a else return; push a 1;
          }''', 'array a; call grow(a) else {}; drop a;', cells=cells)
    mismatch('full')
    fixture(left, '', 'array a; drop a;')
    fixture(right, '', 'array a; drop a; array b; drop b;')
    mismatch('left pool already ended')
    fixture(right, '', 'array a;')
    error = invoke(cli, 'compare', left, right, accept=False)
    require('right pool' in error and 'live handle' in error, error)
    error = invoke(cli, 'compare', example / 'scan.vlib', left, accept=False)
    require('requires a pool client' in error, error)


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        comparisons(sys.argv[1], Path(directory))
