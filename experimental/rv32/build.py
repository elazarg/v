#!/usr/bin/env -S python3 -B
"""Build a checked two-buffer handler for QEMU's RV32 virt machine."""

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STACK_BYTES = 1024
LLVM = os.environ.get('LLVM_VERSION', '21')
FLAGS = ('--target=riscv32-unknown-none-elf', '-march=rv32im_zicsr', '-mabi=ilp32',
         '-mcmodel=medany', '-msmall-data-limit=0', '-ffreestanding', '-O2',
         '-fstack-usage', '-Wall', '-Wextra', '-Werror')


@dataclass(frozen=True)
class Budget:
    width: int
    steps: int
    frames: int
    cells: int


def run(*cmd, env=None):
    subprocess.run([str(arg) for arg in cmd], env=env, check=True, cwd=ROOT)


def prepare(scratch):
    """Compile the experimental Lean modules outside the main Lake graph."""
    (scratch / 'RV32').mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, (
        str(scratch), os.environ.get('LEAN_PATH')))))
    for name in ('IR', 'Loop', 'Eval', 'Lower', 'LLVM'):
        path = Path('RV32') / name
        run('lake', 'env', 'lean', '-R', HERE, '-o', scratch / path.with_suffix('.olean'),
            HERE / path.with_suffix('.lean'), env=env)
    return env


def driver(library, entry, budget, out):
    return ['lake', 'env', 'lean', '--run', HERE / 'Driver.lean', library.resolve(), entry,
            str(budget.width), out, out / 'inputs.txt', str(budget.steps),
            str(budget.frames), str(budget.cells)]


def lower(env, library, entry, budget, out, vectors=()):
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError(f'expected a fresh output directory at {out}')
    inputs = out / 'inputs.txt'
    inputs.write_text(''.join(' '.join(map(str, row)) + '\n' for row in vectors))
    run(*driver(library, entry, budget, out), env=env)


def stack_frame(path, function):
    # Refuse to report a combined bound when a helper survived inlining.
    rows = path.read_text().splitlines()
    if len(rows) != 1:
        raise ValueError(f'expected a single frame in {path}, found {rows}')
    name, size, kind = rows[0].split('\t')
    if name.split(':')[-1] != function or kind != 'static':
        raise ValueError(f'cannot measure {function} in {path}')
    return int(size)


def link(out, width):
    run(f'opt-{LLVM}', '-S', '-passes=default<O2>', out / 'controller.ll',
        '-o', out / 'optimized.ll')
    run(f'clang-{LLVM}', *FLAGS, '-c', out / 'optimized.ll', '-o', out / 'controller.o')
    controller = stack_frame(out / 'controller.su', 'v_step')
    run(f'clang-{LLVM}', *FLAGS, '-c', HERE / 'memory.S', '-o', out / 'memory.o')
    for mode in ('uart', 'audit'):
        define = ['-DAUDIT'] if mode == 'audit' else []
        run(f'clang-{LLVM}', *FLAGS, f'-DWIDTH={width}', f'-DSTACK_BYTES={STACK_BYTES}',
            *define, '-c', HERE / 'virt.c',
            '-o', out / f'{mode}.o')
        run(f'clang-{LLVM}', *FLAGS, *define, '-c', HERE / 'boot.S', '-o', out / f'{mode}-boot.o')
        total = controller + stack_frame(out / f'{mode}.su', 'run')
        if total > STACK_BYTES:
            raise ValueError(f'{mode} frames exceed stack reservation')
        elf = out / f'{mode}.elf'
        run('ld.lld', '-m', 'elf32lriscv', '--gc-sections', f'--defsym=STACK_BYTES={STACK_BYTES}',
            '-T', HERE / 'virt.ld', '-o', elf,
            out / f'{mode}-boot.o', out / f'{mode}.o', out / 'controller.o', out / 'memory.o')
        print(f'{mode} static frame sum={total} bytes (controller={controller})', flush=True)
        run(f'llvm-size-{LLVM}', '-A', elf)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('library', type=Path)
    parser.add_argument('entry')
    parser.add_argument('out', type=Path)
    for field in ('width', 'steps', 'frames', 'cells'):
        parser.add_argument('--' + field, type=int, required=True)
    args = parser.parse_args()
    budget = Budget(args.width, args.steps, args.frames, args.cells)
    out = args.out.resolve()
    try:
        with TemporaryDirectory() as folder:
            lower(prepare(Path(folder)), args.library, args.entry, budget, out)
        link(out, budget.width)
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode) from None
    except (ValueError, OSError) as error:
        parser.exit(1, f'{error}\n')


if __name__ == '__main__':
    main()
