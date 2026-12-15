#!/usr/bin/env -S python3 -B
"""Check COBS packet bodies against independent block codecs and V receipts."""

from random import Random

from bounded import WORD_MAX
from checked_index import fixture
from duplex import array_drop
from library_cases import array_source, cli_path, client_path, push_capacity
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, invoke, require


LIBRARY_FILE = LIBRARY / 'cobs.vlib'
IMPORT = 'use "cobs.vlib";'
BOUNDS = {'encodeCobs': (146, 84), 'decodeCobs': (108, 98)}


def encode(payload):
    if any(word > 255 for word in payload):
        return None
    body = []
    for run in bytes(payload).split(b'\0'):
        full_blocks, tail = divmod(len(run), 254)
        for start in range(0, full_blocks * 254, 254):
            body.extend([255, *run[start:start + 254]])
        body.extend([tail + 1, *run[full_blocks * 254:]])
    return body


def decode(source, size):
    if not 0 < size <= len(source):
        return None
    body = source[:size]
    if any(not 1 <= byte <= 255 for byte in body):
        return None
    decoded = []
    position = 0
    while position < size:
        code = body[position]
        end = position + code
        if end > size:
            return None
        decoded.extend(body[position + 1:end])
        if code != 255 and end < size:
            decoded.append(0)
        position = end
    return decoded


def run_case(cli, path, src, dest_size, size=None):
    if size is None:
        name = 'encodeCobs'
        signature = f'{name}(dst, src)'
        result = encode(src)
    else:
        name = 'decodeCobs'
        signature = f'{name}(dst, src, {size})'
        result = decode(src, size)

    # Distinct values make corruption and writes past the output visible.
    dst = [WORD_MAX - index for index in range(dest_size)]
    failed = result is None or len(result) > dest_size
    expected = dst if failed else result + dst[len(result):]
    expected_count = WORD_MAX if failed else len(result)

    setup = array_source('src', src) + array_source('dst', dst)
    setup.extend((f'call {signature};', 'drop dst;', 'drop src;'))
    src_cap, dst_cap = push_capacity(len(src)), push_capacity(dest_size)
    occupied = src_cap + dst_cap + 2
    seed_peak = max(src_cap + src_cap // 2 + 1, occupied + dst_cap // 2)
    slope, intercept = BOUNDS[name]
    grant = slope * (len(src) + dest_size) + intercept
    seed_budget = len(src) + dest_size + 2 * (src_cap + dst_cap) + 6
    fixture(path, IMPORT, '\n'.join(setup), cells=seed_peak, steps=grant + seed_budget)

    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, f'call {signature} -> ok ')
    actual = fields(event)
    require(actual == dict(result=expected_count, reserved=grant, spent=actual['spent'],
                           returned=grant - actual['spent'], length=dest_size,
                           capacity=dst_cap), event)
    require(0 <= actual['spent'] <= grant, event)
    require(array_words(event) == expected, event)
    account = fields(ledger)
    require(account['cells'] == occupied and 'during' not in account, ledger)
    require(account['held'] == 0 and account['work'] == actual['spent'] + 1, ledger)
    array_drop(lines, 'dst', expected, dst_cap)
    array_drop(lines, 'src', src, src_cap)


def check_example(cli):
    checked = invoke(cli, 'check', LIBRARY_FILE)
    for name, (slope, intercept) in BOUNDS.items():
        line = next(line for line in checked.splitlines() if line.startswith(f'{name}('))
        require(f'steps at_most {slope}*n + {intercept} frames 1 n=sum of lengths' in line, line)
        require('length unchanged capacity unchanged readers unchanged scratch 0' in line, line)
    example = LIBRARY_FILE.with_suffix('.v')
    output = invoke(cli, 'trace', example)
    require(output == example.with_suffix('.out').read_text(), output)
    require('peak cells=18 slots=0 frames=1' in invoke(cli, 'check', example), output)
    require('minimum-initial=1920' in invoke(cli, 'funding', example), example)


def check_vectors(cli, path):
    for payload, body in (
        ([], [1]),
        ([0], [1, 1]),
        ([0, 0], [1, 1, 1]),
        ([0, 255, 0], [1, 2, 255, 1]),
        ([7] * 253, [254] + [7] * 253),
        ([7] * 254, [255] + [7] * 254 + [1]),
        ([7] * 255, [255] + [7] * 254 + [2, 7]),
        ([7] * 254 + [0], [255] + [7] * 254 + [1, 1]),
        ([7] * 508, ([255] + [7] * 254) * 2 + [1]),
    ):
        require(encode(payload) == body and decode(body, len(body)) == payload, (payload, body))
        run_case(cli, path, payload, len(body))
        run_case(cli, path, body + [0, WORD_MAX], len(payload) + 2, len(body))

    # A final full block may omit its empty terminator.
    run_case(cli, path, [255] + [7] * 254, 254, 255)
    # An undersized initialized prefix can have spare capacity.
    run_case(cli, path, [7, 0, 8], 3)
    run_case(cli, path, [5, 1, 2, 3, 4], 3)
    run_case(cli, path, [1], 0, 1)
    run_case(cli, path, [], 0)
    run_case(cli, path, [3, 5, 256], 7)
    run_case(cli, path, [7, WORD_MAX], 5)

    for body, size in (
        ([], 0), ([], 1), ([1], 0), ([1], 2), ([1], WORD_MAX),
        ([2], 1), ([3, 42, 42], 2), ([255] + [7] * 253, 254),
        ([2, 0], 2), ([0], 1), ([256], 1), ([2, 1, 2, WORD_MAX], 4),
        ([1, 1, 0], 3),
    ):
        run_case(cli, path, body, 16, size)


def check_random(cli, path):
    rng = Random(20261215)
    for _ in range(35):
        payload = [rng.randrange(256) if rng.randrange(5) else 0
                   for _ in range(rng.randrange(76))]
        body = encode(payload)
        run_case(cli, path, payload, rng.randrange(len(body) + 4))
        run_case(cli, path, body, len(payload) + rng.randrange(4), len(body))
        # Perturb a valid body, which can yield either a different payload or an error.
        body[rng.randrange(len(body))] = rng.randrange(258)
        run_case(cli, path, body, len(payload) + 5, len(body))


def main():
    cli = cli_path(__doc__)
    check_example(cli)
    with client_path('cobs') as path:
        check_vectors(cli, path)
        check_random(cli, path)
    print('COBS codec checks passed.')


if __name__ == '__main__':
    main()
