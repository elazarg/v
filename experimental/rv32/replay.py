#!/usr/bin/env -S python3 -B
"""Compare checked V, the controller IR, and freestanding RV32 execution."""

from dataclasses import replace
import os
from pathlib import Path
import random
from struct import Struct, pack
from subprocess import PIPE, Popen, run
import sys
from tempfile import TemporaryDirectory

from build import Budget, HERE, ROOT, STACK_BYTES, driver, link, lower, prepare

sys.path.insert(0, str(ROOT / 'tests'))
from indicator import SAMPLE, SERVICE, oracle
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
    budget = Budget(2, 88, 2, 8)
    vectors = [(x,) for x in (*SAMPLE, 256)]
    vectors += [(event, 0, lamp, 123, 456, 77, 88)
                for lamp in (0, 1) for event in range(257)]
    lower(env, SERVICE, 'indicator', budget, out, vectors)
    link(out, budget.width)
    rows = audit(out, budget.width, vectors)
    sample = rows[:len(SAMPLE) + 1]
    commands = b''.join(bytes(row[5:7]) for row in sample if row[0] == 1)
    require(commands == oracle(SAMPLE)[0] and sum(row[-1] for row in sample) == 833,
            'indicator replay changed')
    # Drive the lamp off explicitly at the end of the open-ended stream.
    wire = bytes(range(256)) + SAMPLE + bytes([45])
    live(out, wire, oracle(wire)[0])
    mutation(out, budget, vectors)
    for limit, value, msg in [('steps', 87, 'needs 88 steps'), ('frames', 1, 'needs 2 frames'),
                              ('cells', 7, 'needs 8 cells')]:
        rejected(env, SERVICE, replace(budget, **{limit: value}), folder / limit, msg)
    for name, before, after, msg in [
        ('underpriced', 'grant <= 88', 'grant <= 87', 'grant'),
        ('unsupported', 'let space = 0;', 'let space = 0; for x in output { set space = x; }',
         'expected a fixed edit'),
    ]:
        path = folder / (name + '.vlib')
        source = SERVICE.read_text().replace(before, after)
        if name == 'unsupported':
            # The scan is valid V. Let it reach lowering so this specifically
            # checks rejection by the target and not by source admission.
            source = source.replace('grant <= 88', 'grant <= 3*capacity + 100')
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


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        env = prepare(folder)
        indicator(env, folder)
        packet(env, folder)
    print('Freestanding controller replay passed.')
