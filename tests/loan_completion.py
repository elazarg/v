#!/usr/bin/env -S python3 -B
"""Check success-only word bindings on ownership loans."""

import argparse
from pathlib import Path
import shutil
import tempfile

from duplex import receipt
from loan import check_array, check_summary, fixture, reject, total
from saved_words import owner_summary
from selection_baseline import fields, trace_event
from shortlist import LIBRARY, ROOT, invoke, require


HELPERS = '''
  use "ingest.vlib";
  fn stamp(mut array log, word mark) steps infer {
    for item in log { set item = mark; return; }
  }
  fn addAndRead(mut array log, word amount) returns word steps infer {
    for item in log { set item = item + amount; return item; }
    return amount;
  }
'''
FULL_LOG = 'array log; push log 11; push log 23;'
COMPLETION = '''
  own fn record(array, word sample) returns array {
    borrow appendReading(sample) then word reading {
      if reading == 0 { borrow stamp(17); } else { borrow stamp(reading); }
    } else {
      borrow stamp(99);
    };
  }
'''
PLAIN = '''
  own fn record(array, word sample) returns array {
    borrow appendReading(sample);
    match {
      ok { if sample == 0 { borrow stamp(17); } else { borrow stamp(sample); } }
      full { borrow stamp(99); }
    }
  }
'''


def check_prices(cli, path):
    for cells, sample, words, capacity, plain, pool_work in (
        (4, 0, [17, 23], 2, 15, 21),
        (4, 31, [99, 23], 2, 14, 17),
        (7, 31, [31, 23, 31], 4, 19, 26),
    ):
        grew = capacity == 4
        accepted = sample == 0 or grew
        body = f'{FULL_LOG} let log = call record(log, {sample}); drop log;'
        for code, spent in ((PLAIN, plain), (COMPLETION, plain + accepted)):
            fixture(path, HELPERS + code, body, cells=cells, frames=2)
            check_summary(cli, path, cells=cells, frames=2)
            lines = invoke(cli, 'trace', path).splitlines()
            receipt(lines, 'call record(', need=spent, spent=spent, returned=0, held=0,
                    cells=capacity + 1, peak=cells if grew else capacity + 1)
            check_array(lines, 'drop log ', words, capacity)
            total(lines, work=7 + spent, free=512 - 7 - spent)

        # The pool delivers the same scalar and array, with its own
        # binding cell, argument reads, guard and explicit word drop.
        fixture(path, HELPERS, f'''
          {FULL_LOG}
          call appendReading(log, {sample}) then word reading {{
            if reading == 0 {{ call stamp(log, 17); }} else {{ call stamp(log, word reading); }};
            drop reading;
          }} else {{ call stamp(log, 99); }};
          drop log;
        ''', cells=cells, frames=1)
        lines = invoke(cli, 'trace', path).splitlines()
        status = 'ok' if accepted else 'full'
        event, ledger = trace_event(lines, f'call appendReading(log, {sample}) -> {status} ')
        require(fields(event).get('result') == (sample if accepted else None), event)
        helper_work = 7 if grew else 3
        require(fields(event)['reserved'] == 7 and fields(event)['spent'] == helper_work
                and fields(event)['returned'] == 7 - helper_work, event)
        require(fields(ledger)['work'] == helper_work + 1, ledger)
        check_array(lines, 'drop log ', words, capacity)
        total(lines, work=pool_work, free=512 - pool_work)

    # Allocate the input word and draw the cleanup fuel after the call.
    # The owner spends 20 steps on a resize, plus one pool argument read.
    source = f'''
      {FULL_LOG} word input = 31;
      let log = call record(log, word input);
      draw 2;
      drop input; drop log;
    '''
    fixture(path, HELPERS + COMPLETION, source, cells=8, frames=2, steps=31)
    exact = path.read_text().replace('draw 31;', 'draw 29;')
    path.write_text(exact)
    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, 'call record(log, 31) ')
    require(fields(event) == dict(need=20, spent=20, returned=0, held=0, reads=1), event)
    require(fields(ledger)['work'] == 21 and fields(ledger)['during'] == 8, ledger)
    total(lines, work=31, free=0)
    path.write_text(exact.replace('draw 29;', 'draw 28;').replace('draw 2;', 'draw 3;'))
    reject(cli, path, 'need 21 free steps, only 20 guaranteed')
    path.write_text(exact.replace('frames 2 {', 'frames 1 {', 1))
    reject(cli, path, 'dispatch needs 2 frames, capacity 1')


def check_nested_focus(cli, path):
    decl = HELPERS + '''
      own fn route((array, array), array, word sample) returns ((array, array), array) {
        borrow first.second.appendReading(sample) then word reading {
          borrow second.stamp(reading);
        } else {
          borrow first.first.stamp(99);
        };
      }
    '''
    for space, sample, log, witness, pending, spent in (
        (7, 0, [11, 23], [91], [0], 18),
        (7, 31, [11, 23], [99], [42], 18),
        (11, 31, [11, 23, 31], [91], [31], 22),
    ):
        fixture(path, decl, f'''
          {FULL_LOG}
          array witness; push witness 91;
          array pending; push pending 42;
          let ((witness, log), pending) = call route((witness, log), pending, {sample});
          drop witness; drop log; drop pending;
        ''', cells=space, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        capacity = 4 if len(log) == 3 else 2
        receipt(lines, 'call route(', need=spent, spent=spent, returned=0, held=0,
                cells=5 + capacity, peak=space)
        check_array(lines, 'drop witness ', witness, 1)
        check_array(lines, 'drop log ', log, capacity)
        check_array(lines, 'drop pending ', pending, 1)


def check_fixed(cli, path):
    completion = '''
      borrow first.addAndRead(sample) then word reading {
        borrow second.stamp(reading);
      } else { borrow second.stamp(99); };
    '''
    ordinary = 'borrow first.addAndRead(sample) into reading; borrow second.stamp(reading);'
    body = '''
      array log; push log 11;
      array pending; push pending 73;
      let (log, pending) = call record(log, pending, 31);
      drop log; drop pending;
    '''
    traces = []
    for code in (completion, ordinary):
        fixture(path, HELPERS + f'''
          own fn record(array, array, word sample) returns (array, array) {{ {code} }}
        ''', body, cells=4, frames=2)
        traces.append(invoke(cli, 'trace', path))
    require(traces[0] == traces[1], traces)
    check_array(traces[0].splitlines(), 'drop log ', [42], 1)
    check_array(traces[0].splitlines(), 'drop pending ', [42], 1)


def check_storage(cli, path):
    decl = HELPERS + '''
      fn appendMarker(mut array log, word sample) returns word steps infer {
        try reserve log else return;
        push log sample;
        return sample + 1;
      }
      own fn record(array, word sample) returns array {
        borrow appendMarker(sample) then word reading {
          save reading; take saved;
          borrow stamp(saved);
        } else {};
      }
    '''
    body = 'array log; let log = call record(log, 31); drop log;'
    signature = 'own fn record(array, word sample) returns array'
    claim = signature + ' prove { progress with 2*capacity + 2 free_cells; }'
    proven = decl.replace(signature, claim)
    fixture(path, proven.replace('2*capacity + 2 free_cells', '1 free_cells'))
    reject(cli, path, 'cannot prove progress')
    fixture(path, proven, body, cells=3, frames=2)
    checked = invoke(cli, 'check', path)
    require('progress sufficient free cells 2*capacity + 2' in checked, checked)
    require('verified progress with 2*capacity + 2 free_cells' in checked, checked)

    # An empty buffer can grow into the last free cell. The save runs
    # against the resized owner, so it needs a second free cell at entry.
    fixture(path, proven, body, cells=2, frames=2)
    reject(cli, path, 'save requires one free cell')
    for cells, words in ((1, []), (3, [32])):
        fixture(path, proven, body, cells=cells, frames=2)
        lines = invoke(cli, 'trace', path).splitlines()
        check_array(lines, 'drop log ', words, len(words))
        _, ledger = trace_event(lines, 'call record(')
        require(fields(ledger)['held'] == 0 and fields(ledger).get('during', 1) == cells, ledger)


def check_journal(cli, path):
    # The public adapter can call the forwarding helper or supply the seed
    # directly. Verify the contract before comparing data and actual costs.
    reference = LIBRARY / 'journal-index.vlib'
    candidate = path.parent / reference.name
    shutil.copy(LIBRARY / 'journal.vlib', path.parent)
    client = reference.with_suffix('.v').read_text()
    original = reference.read_text()
    direct = original.replace('journal.appendRecord(item)', 'journal.append(item, 0)')
    require(direct != original, 'missing journal helper call')
    summaries = []
    for code, saving in ((original, 0), (direct, 3)):
        candidate.write_text(code)
        invoke(cli, 'check', candidate, '--against', reference, 'appendIndexed')
        path.write_text(client)
        checked = invoke(cli, 'check', path)
        summaries.append(owner_summary(checked, 'record'))
        require('uses contract appendIndexed' in checked, checked)
        # Successful zero, a nonzero checksum, refusal, and a short index.
        for cells, item, indexed, work in ((6, 7, True, 47), (6, 8, True, 47),
                                           (5, 7, True, 22), (6, 7, False, 43)):
            source = client.replace('index, 7);', f'index, {item});')
            if not indexed:
                source = source.replace('push index 7;', '')
            path.write_text(source)
            lines = invoke(cli, 'trace', path, '--cells', str(cells)).splitlines()
            log = [4294967289] + ([item] if cells == 6 else [])
            check_array(lines, 'drop log ', log, len(log))
            check = [(-sum(log)) % (1 << 32)] if indexed else []
            check_array(lines, 'drop index ', check, len(check))
            total(lines, work=work - saving, free=47 - work + saving)

            # The example consumes all three exits identically. Give just the
            # expected exit a visible effect to detect a mislabeled payload.
            tag = 'Full' if cells == 5 else ('Indexed' if indexed else 'Unindexed')
            probe = source.replace('draw 47;', 'draw 48;').replace('steps 47 ', 'steps 48 ')
            probe = probe.replace(f'{tag} {{}}', f'{tag} {{ reorder (a, b) to (b, a); }}')
            path.write_text(probe)
            swapped = invoke(cli, 'trace', path, '--cells', str(cells)).splitlines()
            check_array(swapped, 'drop log ', check, len(check))
            check_array(swapped, 'drop index ', log, len(log))
            total(swapped, work=work - saving + 1, free=47 - work + saving)
    require(summaries[0] == summaries[1], summaries)


def check_diagnostics(cli, path):
    for owner, code, error in (
        ('array', 'borrow appendReading(sample) then word sample {} else {};', "duplicate word 'sample'"),
        ('array', 'word x = 4; borrow appendReading(sample) then word x {} else {};', "duplicate word 'x'"),
        ('array', 'borrow appendReading(x) then word x {} else {};', "unknown word 'x'"),
        ('array', 'borrow appendReading(sample) then word x { word x = 4; } else {};', "duplicate word 'x'"),
        ('array', 'borrow appendReading(sample) then word x {} else { borrow stamp(x); };', "unknown word 'x'"),
        ('array', 'borrow appendReading(sample) then word x {} else {}; borrow stamp(x);', "unknown word 'x'"),
        ('array', 'borrow appendReading(sample) then word x { save x; } else {};',
         "expected '(cell, array)', found 'array'"),
        ('array', 'borrow addAndRead(sample) then word x {} else { save x; };', "unknown word 'x'"),
        ('array', 'borrow appendReading() then word x {} else {};', 'expects 1 word arguments, got 0'),
        # Reject the call before checking code that depends on an invalid binding.
        ('array', 'borrow stamp(sample) then word x { save missing; } else {};', 'does not return a word'),
        ('array', 'borrow appendReading(sample) into x; save missing;', "use 'then word'"),
        ('array', 'borrow appendReading(sample) then word x {};', "expected 'else'"),
        ('array', 'borrow appendReading(sample) then word x {} else {}', "expected ';'"),
        ('array', 'borrow appendReading(sample) into x;', 'may grow'),
        ('(array, array)', 'borrow appendReading(sample) then word x {} else {};', "expected 'array'"),
        ('(array, array)', 'borrow first.second.appendReading(sample) then word x {} else {};',
         'require a pair of owners'),
    ):
        fixture(path, HELPERS + f'own fn bad({owner}, word sample) returns {owner} {{ {code} }}')
        reject(cli, path, error)

    fixture(path, HELPERS + '''
      fn stream(mut array log, array input) steps infer {
        for item in input { emit log item; }
      }
      own fn bad(array, array) returns (array, array) {
        borrow stream() then word reading {} else {};
      }
    ''')
    reject(cli, path, "'stream' is a stream helper")

    # Libraries resolve references in both arms, even an unreachable
    # refusal arm of a fixed-length helper.
    library = path.with_name('missing.vlib')
    fixture(path, 'use "missing.vlib";')
    for helper, yes, no in (('appendReading', 'call missing();', ''),
                            ('addAndRead', '', 'call missing();')):
        library.write_text(HELPERS + f'''
          own fn bad(array) returns array {{
            borrow {helper}(42) then word reading {{ {yes} }} else {{ {no} }};
          }}
        ''')
        reject(cli, path, "ownership function 'missing' is not visible in this library")

    # The same name can be used in the refusal arm and again after the join.
    decl = HELPERS + '''
      own fn reuse(array, word sample) returns array {
        borrow appendReading(sample) then word reading {
          borrow stamp(reading);
        } else {
          word reading = 73; borrow stamp(reading);
        };
        word reading = 4; borrow stamp(reading);
      }
    '''
    for cells, words, capacity in ((4, [4, 23], 2), (7, [4, 23, 31], 4)):
        fixture(path, decl, f'{FULL_LOG} let log = call reuse(log, 31); drop log;',
                cells=cells, frames=2)
        check_array(invoke(cli, 'trace', path).splitlines(), 'drop log ', words, capacity)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / 'loan-completion.v'
        shutil.copy(LIBRARY / 'ingest.vlib', path.parent)
        check_prices(cli, path)
        check_nested_focus(cli, path)
        check_fixed(cli, path)
        check_storage(cli, path)
        check_journal(cli, path)
        check_diagnostics(cli, path)
    print('Ownership loan completion checks passed.')


if __name__ == '__main__':
    main()
