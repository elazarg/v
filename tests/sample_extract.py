#!/usr/bin/env -S python3 -B
"""Compare inline edits, word helpers and fixed array calls inside checked visits."""

from bounded import compress_reference, fixture, trace
from checked_index import scalar_call
from join import SAMPLE_DROPS, WORD_MAX
from library_cases import cli_path, client_path
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, MODES, invoke, require


AMOUNT = '''
fn dropAmount(word sample, word reference) returns word steps infer {
  if sample > reference { return sample - reference; }
  return 0;
}
'''
WRITE = '''
fn writeAt(mut array a, word pos, word value) steps infer {
  if index i = pos in a { store a[i] value; }
}
'''
INLINE = '''if sample > reference {
        set dropSize = sample - reference;
      } else {
        set dropSize = 0;
      }
      store samples[current] dropSize;'''
STORE = 'store samples[current] dropAmount(sample, reference);'
FACTORED = AMOUNT + SAMPLE_DROPS.replace('  let dropSize = 0;\n', '').replace(INLINE, STORE)
WRITING = WRITE + FACTORED.replace(
    STORE, 'call writeAt(samples, position - 1, dropAmount(sample, reference));')


def edit(cli, path, source, command, words, expected, accesses, grant, spent, depth):
    capacity = fixture(path, source, words, f'call {command};', frames=depth)
    lines = trace(cli, path, accesses)
    event, ledger = trace_event(lines, f'call {command} -> ok ')
    require(array_words(event) == expected, event)
    require(fields(event) == dict(reserved=grant, spent=spent, returned=grant-spent,
                                  length=len(words), capacity=capacity), event)
    require(fields(ledger)['work'] == spent + 1 and fields(ledger)['cells'] == capacity + 1, ledger)
    summary = invoke(cli, 'check', path)
    require(f'slots=0 frames={depth}' in summary, summary)


def samples(cli, path, words, expected, accesses, work):
    # Removing dropSize saves two at entry. dropAmount adds one per store.
    # Replacing the store adds seven more: three for position - 1, one
    # dispatch and five in writeAt, less the old address and store ticks.
    stores = sum(op.startswith('store ') for op in accesses)
    n = len(words)
    for source, grant, spent, depth in [
        (SAMPLE_DROPS, 32*n + 10, work, 1),
        (FACTORED, 33*n + 8, work - 2 + stores, 1),
        (WRITING, 40*n + 8, work - 2 + 8*stores, 2),
    ]:
        edit(cli, path, source, 'encodeSampleDrops(data, 3)', words, expected, accesses,
             grant, spent, depth)


def wrong_value(cli, path):
    # Reading a word and using a literal have the same price here. The
    # trace and receipt agree, but only the original writes the drop of six.
    store = 'store a[i] value;'
    require(WRITING.count(store) == 1, WRITING)
    broken = WRITING.replace(store, 'store a[i] 0;')
    edit(cli, path, broken, 'encodeSampleDrops(data, 3)', [9], [0],
         ['load 0', 'store 0'], 48, 48, 2)


def shipping(cli):
    path = LIBRARY / 'shipping.v'
    funding = invoke(cli, 'funding', path)
    require('work<=47 minimum-initial=64 limiting-transfer=6 gate=29' in funding, funding)
    invoke(cli, 'check', path, '--draw', '64')
    short = invoke(cli, 'check', path, '--draw', '63', accept=False)
    require('need 29 free steps, only 28 guaranteed' in short, short)
    shallow = invoke(cli, 'check', path, '--frames', '1', accept=False)
    require('dispatch needs 2 frames, capacity 1' in shallow, shallow)


def nested_frames(cli, path):
    # writeFirst pays two for its check, two arguments, one dispatch and
    # five in writeAt. The two calls below reuse the same two child frames.
    program = WRITE + '''
      fn writeFirst(mut array a, word value) steps infer {
        if index i = 0 in a { call writeAt(a, 0, value); }
      }
      fn twice(mut array a) steps infer {
        if index i = 0 in a {
          call writeFirst(a, 3);
          call writeFirst(a, 7);
        }
      }
    '''
    edit(cli, path, program, 'twice(data)', [9], [7], ['store 0', 'store 0'], 26, 26, 3)
    shallow = invoke(cli, 'check', path, '--frames', '2', accept=False)
    require('dispatch needs 3 frames, capacity 2' in shallow, shallow)


def prices(cli, path):
    # Inlining removes the nested dispatch from every potential visit.
    fixture(path, WRITING, [], '', frames=2)
    for mode in MODES:
        rate, depth = (39, 1) if mode.startswith('inline') else (40, 2)
        bound = f'{rate}*n + 8'
        price = invoke(cli, 'price', path, 'encodeSampleDrops', mode, bound, str(depth))
        require(f'target steps at_most {bound} frames {depth}' in price, price)
        quote = invoke(cli, 'quote', path, 'encodeSampleDrops', mode, '7', '8', '--words', '3')
        grant = 7*rate + 8
        require(fields(quote) == dict(reserved=grant, frames=depth, ceiling=grant), quote)


def links(cli, path):
    library = (LIBRARY / 'links.vlib').read_text()
    inline = library[library.index('fn compressLinks'):]
    store = 'store links[node] root;'
    require(inline.count(store) == 1, inline)
    writing = WRITE + inline.replace(store, 'call writeAt(links, position, root);')
    for words, start in [([], 0), ([0], 0), ([1, 2, 3, 3], 0), ([3, 2, 1, 4, 4], 0),
                         ([1, 2, 0], 1), ([1, WORD_MAX, 0], 0)]:
        expected, accesses, owning_work = compress_reference(words, start)
        # The borrowed body omits three steps in the owning wrapper.
        # Here the position is already available, so each store adds five.
        work = owning_work - 3
        stores = sum(op.startswith('store ') for op in accesses)
        command = f'compressLinks(data, {start})'
        edit(cli, path, inline, command, words, expected, accesses, 25*len(words) + 17, work, 1)
        edit(cli, path, writing, command, words, expected, accesses,
             30*len(words) + 17, work + 5*stores, 2)


RETAINED = '''
  fn remaining(word t) returns word steps infer {
    if t == 0 { return 0; }
    return t - 1;
  }
  fn change(mut array a, word offset, word delta) returns word steps infer {
    if delta == 0 { return 1; }
    if index current = offset in a { store a[current] delta; }
    return 1;
  }
  fn reading(mut array data, word pos, word x) returns word steps infer {
    if index i = pos in data {
      call change(data, pos, remaining(x)) into pos;
      load data[i] into x;
    }
    return x + pos;
  }
'''


def retained(cli, path):
    # Binding the result changes pos to one. A hit still reads cell zero,
    # including any update by the callee. The call costs at most 17 steps
    # (seven for arguments, one dispatch, eight in change, one binding).
    for pos, x, result, spent, words, accesses in [
        (0, 0, 9, 18, [8, 9], ['load 0']),  # Both helpers return early.
        (0, 1, 9, 20, [8, 9], ['load 0']),  # Only change returns early.
        (0, 4, 4, 25, [3, 9], ['store 0', 'load 0']),
        (2, 4, 6, 6, [8, 9], []),
    ]:
        command = f'reading(data, {pos}, {x})'
        fixture(path, RETAINED, [8, 9], f'call {command};', frames=2)
        scalar_call(trace(cli, path, accesses), command, result=result, reserved=25,
                    spent=spent, words=words, capacity=2)
        if x == 0 or pos == 2:
            # Dispatch reserves the nested depth even when the probe misses.
            shallow = invoke(cli, 'check', path, '--frames', '1', accept=False)
            require('dispatch needs 2 frames, capacity 1' in shallow, shallow)
        if x == 0:
            # Setup spends six. The early returns refund seven after admission.
            invoke(cli, 'check', path, '--draw', '32')
            short = invoke(cli, 'check', path, '--draw', '31', accept=False)
            require('need 26 free steps, only 25 guaranteed' in short, short)


if __name__ == '__main__':
    checker = cli_path(__doc__)
    with client_path() as client:
        edit(checker, client, WRITE, 'writeAt(data, 0, 6)', [9], [6], ['store 0'], 5, 5, 1)
        samples(checker, client, [], [], [], 10)
        samples(checker, client, [9], [6], ['load 0', 'store 0'], 42)
        wrong_value(checker, client)
        samples(checker, client, [1], [0], ['load 0', 'store 0'], 40)
        samples(checker, client, [0, 9], [0, 9], ['load 0'], 19)
        samples(checker, client, [WORD_MAX], [WORD_MAX], ['load 0'], 27)
        samples(checker, client, [20, 6, WORD_MAX, 7, 4, 0, 30], [14, 0, WORD_MAX, 3, 4, 0, 30],
                ['load 0', 'load 1', 'store 0', 'load 1', 'load 2', 'store 1', 'load 2',
                 'load 3', 'load 4', 'store 3', 'load 4', 'load 5', 'store 4', 'load 5'], 162)
        prices(checker, client)
        nested_frames(checker, client)
        links(checker, client)
        retained(checker, client)
    shipping(checker)
    print('Fixed helpers passed. A wrong store matched the access order and price but changed the result.')
