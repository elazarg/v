#!/usr/bin/env -S python3 -B
"""Compare checked V, the controller IR, and freestanding RV32 execution."""

import argparse
from dataclasses import replace
from hashlib import sha256
import json
import os
from pathlib import Path
import random
from struct import Struct, pack
from subprocess import PIPE, Popen, run
import sys
from tempfile import TemporaryDirectory

from build import Budget, HERE, ROOT, STACK_BYTES, driver, link, lower, prepare

sys.path.insert(0, str(ROOT / 'tests'))
from indicator import SAMPLE, SERVICE, expected_work, oracle
from shortlist import require


def machine(elf):
    return [os.environ.get('QEMU_RV32', 'qemu-system-riscv32'), '-M', 'virt',
            '-smp', '1', '-bios', 'none', '-display', 'none', '-monitor', 'none',
            '-icount', 'shift=0', '-serial', 'stdio', '-kernel', elf]


def audit(out, width, vectors):
    expected = [tuple(map(int, row.split())) for row in
                (out / 'expected.txt').read_text().splitlines()]
    require(len(expected) == len(vectors), 'missing reference cases')
    requests = bytearray()
    for row in vectors:
        require(len(row) in (1, 5 + width), f'invalid test row {row}')
        requests += pack(f'<B{len(row)}I', len(row) > 1, *row)
    requests.append(2)
    proc = run(machine(out / 'audit.elf'), input=requests, capture_output=True,
               check=True, timeout=30)
    record = Struct(f'<{6 + width}I')
    data = proc.stdout
    require(data[:1] == b'V' and len(data) == 5 + len(expected) * record.size,
            f'bad UART framing ({len(data)} bytes) {proc.stderr!r}')
    counts = []
    for i, actual in enumerate(record.iter_unpack(data[1:-4])):
        # Both sides report the tag and all words. The last field is in
        # different units and deliberately stays out of the equality test.
        require(actual[:-1] == expected[i][:-1],
                f'case {i} {vectors[i]}: RV32 {actual}, V {expected[i]}')
        counts.append(actual[-1])
    watermark = int.from_bytes(data[-4:], 'little')
    require(0 < min(counts) <= max(counts) < 100000 and watermark < STACK_BYTES,
            'invalid guest counters')
    print(f'{len(expected)} dispatches matched, minstret delta {min(counts)}..{max(counts)}, '
          f'audit stack touched {watermark} bytes', flush=True)
    # Keep raw per-event pairs in their respective units. A failed
    # mutation never reaches this point and cannot overwrite a good run.
    (out / 'counters.json').write_text(json.dumps({
        'audit_sha256': sha256((out / 'audit.elf').read_bytes()).hexdigest(),
        'stack_watermark_bytes': watermark,
        'dispatches': [dict(input=row, steps=ref[-1], minstret=count)
                       for row, ref, count in zip(vectors, expected, counts, strict=True)]
    }, sort_keys=True))
    return expected


def live(out, inputs, expected):
    # A live UART has no EOF. Read through the final complete command, then
    # stop the VM from the harness. Closing stdin alone cannot stop the board.
    from select import select
    with Popen(machine(out / 'uart.elf'), stdin=PIPE, stdout=PIPE, bufsize=0) as guest:
        try:
            guest.stdin.write(inputs)
            data = bytearray()
            while len(data) < len(expected):
                require(select([guest.stdout], [], [], 5)[0], 'UART stalled')
                chunk = guest.stdout.read(4096)
                require(chunk, 'unexpected UART disconnect')
                data.extend(chunk)
            require(data == expected, f'UART {data!r}, expected {expected!r}')
            require(not select([guest.stdout], [], [], 0.1)[0], 'unexpected trailing UART output')
        finally:
            guest.kill()
    print(f'live UART matched {len(expected)} bytes', flush=True)


def rejected(env, library, budget, out, message):
    # Use the same driver as build.py, with a captured diagnostic.
    cmd = driver(library, 'indicator', budget, out)
    out.mkdir()
    (out / 'inputs.txt').touch()
    proc = run(cmd, env=env, cwd=ROOT, text=True, capture_output=True, timeout=30)
    require(proc.returncode != 0 and message in proc.stderr and not (out / 'controller.ll').exists(),
            f'expected rejection containing {message!r}, got {proc.stderr!r}')


def mutation(out, budget, vectors):
    # Keep V and the oracle unchanged. Only the target turns on at 29.
    ir = out / 'controller.ll'
    source = ir.read_text()
    require(source.count(', 30\n') == 1, 'missing threshold in LLVM')
    ir.write_text(source.replace(', 30\n', ', 29\n'))
    link(out, budget.width)
    try:
        audit(out, budget.width, vectors)
    except ValueError as error:
        require(str(error).startswith('case 1 (30,): RV32'), str(error))
        print('Detected the changed LLVM threshold at the second event.', flush=True)
        return
    raise ValueError('changed LLVM threshold went undetected')


def indicator(env, folder):
    out = folder / 'indicator'
    budget = Budget(2, 82, 2, 8)
    vectors = [(x,) for x in (*SAMPLE, 256)]
    vectors += [(event, 0, lamp, 123, 456, 77, 88)
                for lamp in (0, 1) for event in range(257)]
    lower(env, SERVICE, 'indicator', budget, out, vectors)
    link(out, budget.width)
    rows = audit(out, budget.width, vectors)
    sample = rows[:len(SAMPLE) + 1]
    commands = b''.join(bytes(row[5:7]) for row in sample if row[0] == 1)
    require(commands == oracle(SAMPLE)[0] and sum(row[-1] for row in sample) == expected_work(SAMPLE),
            'indicator replay changed')
    # Drive the lamp off explicitly at the end of the open-ended stream.
    wire = bytes(range(256)) + SAMPLE + bytes([45])
    live(out, wire, oracle(wire)[0])
    mutation(out, budget, vectors)
    for limit, value, msg in [('steps', 81, 'needs 82 steps'), ('frames', 1, 'needs 2 frames'),
                              ('cells', 7, 'needs 8 cells')]:
        rejected(env, SERVICE, replace(budget, **{limit: value}), folder / limit, msg)
    for name, before, after, msg in [
        ('underpriced', 'grant <= 82', 'grant <= 81', 'grant'),
        ('unsupported', 'let space = 0;',
         'let space = 0; if index at = 0 in output { swap output[at] output[at]; }',
         'swap is outside the native subset'),
    ]:
        path = folder / (name + '.vlib')
        source = SERVICE.read_text().replace(before, after)
        if name == 'unsupported':
            # The swap is valid V. Let it reach lowering so this specifically
            # checks rejection by the target and not by source admission.
            source = source.replace('grant <= 82', 'grant <= 100')
        path.write_text(source)
        rejected(env, path, budget, folder / name, msg)


def packet(env, folder):
    # Each module has its own private adjust. Include overflowing arithmetic,
    # zero divisors and an index whose source changes before the store.
    out = folder / 'packet'
    budget = Budget(2, 75, 2, 8)
    rng = random.Random(49)
    wire = bytes(range(256)) + rng.randbytes(256)
    vectors = [(x,) for x in (*wire, 256)]
    lower(env, HERE / 'packet/packet.vlib', 'sample', budget, out, vectors)
    link(out, budget.width)
    rows = audit(out, budget.width, vectors)
    checksum = 0
    payload = bytearray()
    for event, row in zip(wire, rows):
        checksum = (checksum * 257 + event) % 2**32
        first = (checksum // event if event else checksum) % 256
        second = min(255, (checksum - event) % 2**32 // event) if event else 0
        payload.extend((first, second))
        require(row[:-1] == (1, 2, checksum, 0, 0, first, second), f'packet oracle {row}')
    require(rows[-1][0] == 3, 'missing packet End')
    live(out, wire, payload)


def editor(env, folder):
    out = folder / 'editor'
    budget = Budget(32, 455, 2, 38)
    # Include full-buffer rejection, deletion while empty, reusing a stale
    # output buffer, tabs near the end of the prefix and EOF with pending data.
    wire = (b'\x08\x00\nabc\x08X\tY\t\n' + b'A' * 33 + b'\x08B\n' +
            bytes(range(256)) + b'\nlast\n')
    vectors = [(x,) for x in wire + b'unfinished'] + [(256,)]
    lower(env, HERE / 'editor.vlib', 'editLine', budget, out, vectors)
    link(out, budget.width)
    rows = audit(out, budget.width, vectors)
    pending = bytearray()
    payload = bytearray()
    for i, ((event,), row) in enumerate(zip(vectors, rows)):
        tag = 0
        if event in (10, 256):
            tag = 3 if event == 256 and not pending else 1
            text = pending.replace(b'\t', b' ')
            require(row[1] == len(text) and bytes(row[5:5+row[1]]) == text, row)
            if i < len(wire):
                payload.extend(text)
            pending.clear()
        elif event == 8:
            if pending:
                pending.pop()
            else:
                tag = 2
        elif event == 0 or len(pending) == budget.width:
            tag = 2
        else:
            pending.append(event)
        require(row[0] == tag and row[2] == len(pending), (event, row))
        require(bytes(row[5:5+len(pending)]) == pending, (event, row))
    live(out, wire, payload)


def limbs(env, folder):
    out = folder / 'limbs'
    budget = Budget(9, 164, 2, 15)
    rng = random.Random(51)
    mask = 2**32 - 1
    vectors = []
    for count in (0, 1, 4, 8, 9, 10, 255):
        for stop in range(budget.width + 1):
            data = [rng.getrandbits(32) for _ in range(budget.width)]
            if stop < budget.width:
                # Force a zero result at this visit without changing earlier ones.
                carry = mask
                for x in data[::-1][:stop]:
                    carry = (x * mask + carry) >> 32
                data[-1-stop] = carry
            vectors.append((count, 0, 0, 37, 42, *data))
    lower(env, HERE / 'limbs.vlib', 'multiply', budget, out, vectors)
    link(out, budget.width)
    rows = audit(out, budget.width, vectors)
    for vector, row in zip(vectors, rows):
        expected = list(vector[5:])
        carry = mask
        for j in range(1, min(budget.width, vector[0]) + 1):
            carry, expected[-j] = divmod(expected[-j] * mask + carry, mask + 1)
            if expected[-j] == 0:
                break
        require(row[:-1] == (0, carry, carry, 37, 42, *expected), (vector, row))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--measurements', type=Path, help='write the four successful audit runs')
    options = parser.parse_args()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        env = prepare(folder)
        indicator(env, folder)
        packet(env, folder)
        editor(env, folder)
        limbs(env, folder)
        if options.measurements:
            results = {name: json.loads((folder / name / 'counters.json').read_text())
                       for name in ('indicator', 'packet', 'editor', 'limbs')}
            options.measurements.write_text(json.dumps(results, sort_keys=True, indent=2) + '\n')
    print('Freestanding controller replay passed.')
