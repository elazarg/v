#!/usr/bin/env -S python3 -B
"""Extract helpers on advancing, idle and final paths of an amortized visit."""

from bounded import WORD_MAX, fixture, trace
from checked_index import scalar_call
from guarded_work import HELPER as REMAINING
from indexed_inputs import check_call, source
from library_cases import cli_path, client_path
from loan import fixture as pool, reject
from packed_reads import PROOF
from sample_extract import WRITE
from shortlist import MODES, invoke, require
from visit_budget import ADVANCE, GUARD, PAIRS


ADD = '''
  fn addReading(mut array data, word total, word reading) returns word steps infer {
    return total + reading;
  }
'''
ORIGINAL = PAIRS[PAIRS.index('  fn unpackReadings'):PAIRS.index('  draw 1000;')]
WRITING = WRITE + ORIGINAL.replace('store data[last] reading;',
                                   'call writeAt(data, pos + 1, reading);')
IDLE = 'call addReading(data, checksum, reading) into checksum;'
BOTH = ADD + WRITING.replace('set checksum = checksum + reading;', IDLE)
WORDS = [120, 3, 137, 8, 152]
EXPECTED = [120, 123, 137, 145, 152]
ACCESSES = ['load 0', 'load 1', 'store 1', 'load 2', 'load 3', 'store 3']


def run(cli, path, program, words, start, expected, result, accesses, grant, work, depth):
    command = f'unpackReadings(data, {start})'
    capacity = fixture(path, program, words, f'call {command};', frames=depth)
    summary = invoke(cli, 'check', path)
    require(f'slots=0 frames={depth}' in summary, summary)
    scalar_call(trace(cli, path, accesses), command, result=result, reserved=grant,
                spent=work, words=expected, capacity=capacity)


def packed(cli, path):
    # No final break when the visit limit is exhausted.
    run(cli, path, BOTH, [], 0, [], 0, [], 25, 12, 2)
    run(cli, path, BOTH, [WORD_MAX, 3], 0, [WORD_MAX, 2], 2, ACCESSES[:3], 75, 62, 2)

    # A timed argument raises the idle ceiling to 18 and the rate to 28.
    # remaining(0) saves two, so these two pairs cost 12 + 2*(37 + 18) - 2.
    timed = REMAINING + BOTH.replace(IDLE, 'call addReading(data, checksum, remaining(reading)) into checksum;')
    run(cli, path, timed, [0, 0, 2, 3], 0, [0, 0, 2, 5], 4, ACCESSES, 137, 120, 2)

    # Same charge, checksum and accesses, wrong stored words.
    wrong = BOTH.replace('store a[i] value;', 'store a[i] 0;')
    run(cli, path, wrong, WORDS, 0, [120, 0, 137, 0, 152], 268, ACCESSES, 150, 123, 2)

    # Two advancing visits, two idle visits, then an eleven-step miss.
    # writeAt replaces a three-step store by 4 argument steps + 1 dispatch + 5 body.
    # addReading replaces a four-step assignment by 2 + 1 + 4 + 1 for the result.
    # The static break allowance is 13, including a possible second probe miss.
    for program, peak, idle, rate, depth in [
        (ORIGINAL, 30, 9, 20, 1),
        (WRITING, 37, 9, 23, 2),
        (BOTH, 37, 13, 25, 2),
    ]:
        work = 12 + 2 * (peak + idle) + 11
        for variant, grant in [(program.replace(PROOF, ''), 5*peak + 12), (program, 5*rate + 25)]:
            run(cli, path, variant, WORDS, 0, EXPECTED, 268, ACCESSES, grant, work, depth)

    # Setup costs 17. The outer dispatch needs 151 even though it spends 124.
    invoke(cli, 'check', path, '--draw', '168')
    short = invoke(cli, 'check', path, '--draw', '167', accept=False)
    require('need 151 free steps, only 150 guaranteed' in short, short)
    shallow = invoke(cli, 'check', path, '--frames', '1', accept=False)
    require('dispatch needs 2 frames, capacity 1' in shallow, shallow)

    for mode in MODES:
        # Removing dispatch lowers both M and I by one, leaving slope 12.
        rate, depth = (24, 1) if mode.startswith('inline') else (25, 2)
        bound = f'{rate}*n + 25'
        price = invoke(cli, 'price', path, 'unpackReadings', mode, bound, str(depth))
        require(f'target steps at_most {bound} frames {depth}' in price, price)

    # The public price drives admission even when the body is unchanged.
    # Raising writeAt's bound from 5 to 8 gives M=40, I=9 and slope 16.
    padded = WRITING.replace('steps infer', 'steps at_most 3 + 5', 1)
    run(cli, path, padded, WORDS, 0, EXPECTED, 268, ACCESSES, 150, 115, 2)
    variable = WRITING.replace('steps infer', 'steps at_most n + 5', 1)
    pool(path, variable)
    reject(cli, path, "amortize requires a constant step bound for 'writeAt'")
    run(cli, path, variable.replace(PROOF, ''), WORDS, 0, EXPECTED, 268, ACCESSES, 222, 115, 2)


def cursor(cli, path):
    reset = 'call addReading(data, 40, 2) into pos;'
    final = GUARD.replace('break;', reset + ' break;')
    program = ADD + ORIGINAL.replace(GUARD, final).replace('return checksum;', 'return pos;')
    # A final call may overwrite pos. The new break costs 7 + 8, raising B to 15.
    run(cli, path, program, [3, 9], WORD_MAX, [3, 9], 42, [], 67, 27, 2)

    for old, new in [(IDLE, reset), (ADVANCE, reset + ADVANCE), (ADVANCE, ADVANCE + reset),
                     (GUARD, reset + GUARD)]:
        pool(path, BOTH.replace(old, new))
        reject(cli, path, "amortize cannot track a cursor overwritten by a call before 'next'")

    helpers = '''
      fn sweep(mut array a) steps infer { for x in a { set x = x + 1; } }
      fn grow(mut array a) steps infer { try reserve a else return; push a 1; }
    '''
    for fn, reason in [('sweep', "amortize requires a constant step bound for 'sweep'"),
                       ('grow', 'may grow or fail')]:
        call = f'call {fn}(data);'
        for old, new in [(ADVANCE, call + ADVANCE), (GUARD, final.replace(reset, call))]:
            pool(path, helpers + ORIGINAL.replace(old, new))
            reject(cli, path, reason)


def reader(cli, path):
    program = WRITE + '''
      fn copyOdds(mut array dst, array src) returns word steps infer {
        let pos = 0;
        let item = 0;
        repeat len(src) prove { amortize pos by 2; } {
          if pos > 4294967293 { break; }
          if index odd = pos + 1 in src {
            load src[odd] into item;
            call writeAt(dst, pos, item);
            load src[odd] into item;
            set pos = pos + 2;
            next;
          } else { break; }
        }
        return pos;
      }
    '''
    # M=25, I=0 and B=9. The second helper misses on the shorter output,
    # saving three steps. Both calls preserve the checked reader position.
    for dst, expected, writes, work in [([8, 9, 6], [2, 9, 4], ['store 2'], 67),
                                        ([8], [2], [], 64)]:
        arrays = {'dst': dst, 'src': [1, 2, 3, 4, 5]}
        command = 'copyOdds(dst, src)'
        pool(path, program, source(arrays, command), cells=20, frames=2)
        trace(cli, path, ['load src 1', 'store 0', 'load src 1', 'load src 3', *writes, 'load src 3'])
        check_call(cli, path, arrays, command, expected, result=4,
                   charge=(17 + 13 * (len(dst) + 5), work))


if __name__ == '__main__':
    checker = cli_path(__doc__)
    with client_path() as client:
        packed(checker, client)
        cursor(checker, client)
        reader(checker, client)
    print('Amortized helper prices, cursor updates, reader scopes and wrong-store control passed.')
