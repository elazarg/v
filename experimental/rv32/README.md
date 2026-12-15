# Freestanding V controllers on RV32

The [indicator](../../examples/io/indicator.vlib) and a [rolling checksum](packet/packet.vlib) compile to 32-bit RISC-V ELF images. The processor boots into a small UART driver and calls the compiled V function on each byte. There is no OS, Lean runtime, libc, heap or host callback in the image.

## Run it

From the repository root, use the project's Lean toolchain, Python 3, LLVM 21 (`opt-21`, `clang-21`, `llvm-size-21`), `ld.lld` and `qemu-system-riscv32`. Set `QEMU_RV32` to select another path to the emulator. All generated files stay outside the checkout with these commands.

```sh
lake build
python3 -B experimental/rv32/replay.py

out=$(mktemp -d)
python3 -B experimental/rv32/build.py examples/io/indicator.vlib indicator "$out" \
  --width 2 --steps 88 --frames 2 --cells 8
cat "$out/controller.ll"
qemu-system-riscv32 -M virt -smp 1 -bios none -display none -monitor none \
  -serial stdio -kernel "$out/uart.elf"
```

The UART reads raw bytes. In a terminal, type a space, Enter and then the digit `1`. Enter (CR or LF) is below 31 and turns the lamp on. The ASCII byte for `1` is 49 and turns it off. Stop QEMU with Ctrl-C. The live loop has no EOF signal. The replay uses a separate binary protocol for EOF and state inspection.

## What happens at build time

1. [Library.loadBundle](../../V/Library.lean) keeps each source module with its defining scope. [Lower](RV32/Lower.lean) uses the ordinary checker and [pipe admission](../../V/Pipe.lean) on that same link. The compiler rejects insufficient grants, frames or cells. Two private helpers called `adjust` in the checksum example resolve to different definitions.
2. The [controller IR](RV32/IR.lean) records the checked entry allowance, kernel prices and slot numbers. Pure calls take words. An edit gets a single writable array. The router selects the owner to lend and returns a tagged pair. The saved index of a successful probe stays valid if the original offset variable is reassigned. `controller.vir` is a diagnostic dump.
3. The [interpreter](RV32/Eval.lean) and [LLVM emitter](RV32/LLVM.lean) consume the same IR. LLVM gets unsigned comparisons, wrapping arithmetic and guarded division and remainder. The emitter substitutes a safe divisor before evaluating a division by zero, then selects V's result. Entry and kernel prices are metadata on the generated functions. Inspection of `optimized.ll` shows which calls survived optimization.
4. [build.py](build.py) runs LLVM optimization, compiles the object and links the same controller object into two executables. [Boot code](boot.S) clears BSS and sets up the stack. The [linker script](virt.ld) confines the image to a 16 KiB region in QEMU RAM. [Board code](virt.c) provides the polling UART and test shutdown. A successful byte write provides no evidence that a physical actuator changed state.

## Target interface

`v_step(state, output, event)` takes disjoint aligned pointers to four initialized 32-bit state words and `width` initialized output words. Both buffers stay live across dispatches. Inputs are bytes or 256 for EOF. The return codes are 0 for Read, 1 for Write, 2 for Reject and 3 for End. The live driver skips rejected bytes. On Write it checks the length in state word zero and validates every output byte before sending any. The driver waits for UART readiness without a timeout.

`audit.elf` starts by sending the byte `V`. Request byte 0 is followed by an event. Request byte 1 takes an event and replacement values for both buffers. The reply contains the tag, all state and output words and a counter delta around the call. Request byte 2 returns the stack watermark and stops the VM. All fields after the request byte are little-endian 32-bit words. This test interface allows arbitrary initial states and belongs only in the audit image.

## Measurements and limits

The [replay](replay.py) compares the ordinary V handler, the IR interpreter and the audit image at every dispatch, including inactive words. It separately runs the live images against Python models. Changing just the LLVM turn-on threshold from 30 to 29 produces a disagreement on sample two. Other controls lower each budget by one, underprice a source contract and supply a valid V loop outside the target subset.

| LLVM 21, QEMU 10.2, RV32IM with Zicsr | Indicator | Checksum |
| --- | ---: | ---: |
| Abstract steps per dispatch, upper bound | 88 | 75 |
| Dispatches compared | 525 | 513 |
| Live UART bytes compared | 22 | 1,024 |
| Live code bytes | 508 | 448 |
| Live BSS bytes | 24 | 24 |
| Live static frame sum in bytes | 32 | 32 |
| Observed audit `minstret` delta | 13–28 | 8–27 |

The indicator inputs cover the ten-sample session and EOF, then all 257 events from each lamp state. The other words have fixed sentinel values in those independent cases. The checksum stream covers every byte, 256 more seeded samples and EOF. The two private helpers exercise wrapping multiplication, zero divisors, eager selection and an offset that changes before a store.

Both images reserve 1,024 stack bytes. The build checks Clang's static stack reports for a single driver frame and a single controller frame, and rejects other report shapes. The audit driver reported 48 bytes and touched at least 36 bytes of the stack pattern. Pattern scanning can miss untouched frame space. The instruction measurements use QEMU `-icount shift=0` and cover the call window, including argument setup and instrumentation. Startup, serial waits and device latency are outside that window. These are observations for this build. They establish neither a cycle bound nor a conversion from V steps.

The backend accepts two-buffer handlers with terminal branches, direct loans and fixed edits. All word and array helpers in the linked modules must lower, even unused ones. Loops, buffer growth, general linear values, continuations and recovery remain outside the subset. V's proofs cover source admission. The lowering, LLVM toolchain and hardware interface are tested by comparison. No proof connects the ELF to the source yet, and target savings do not change source credits.
