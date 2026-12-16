# Freestanding V controllers on RV32

The [indicator](../../examples/io/indicator.vlib), [rolling checksum](packet/packet.vlib), [line editor](editor.vlib) and [limb arithmetic test](limbs.vlib) compile to 32-bit RISC-V ELF images. The processor boots into a small UART driver and calls the compiled V function on each byte. There is no OS, Lean runtime, libc, heap or host callback in the image.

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

[CI](../../.github/workflows/check.yml) uses LLVM 18 and QEMU from the runner distribution. To reproduce that selection, put the corresponding `ld.lld` on PATH and set `LLVM_VERSION=18`. The default remains LLVM 21. Pass `--measurements measurements.json` to the replay to retain the input, abstract steps and instruction delta of every dispatch, the audit image digest and the stack watermark. CI uploads this file only after all four images and the mutation controls pass. Tool versions appear in the job log. Counter ranges can vary with the toolchain.

The UART reads raw bytes. In a terminal, type a space, Enter and then the digit `1`. Enter (CR or LF) is below 31 and turns the lamp on. The ASCII byte for `1` is 49 and turns it off. Stop QEMU with Ctrl-C. The live loop has no EOF signal. The replay uses a separate binary protocol for EOF and state inspection.

## Try the line editor

```sh
out=$(mktemp -d)
python3 -B experimental/rv32/build.py experimental/rv32/editor.vlib editLine "$out" \
  --width 32 --steps 455 --frames 2 --cells 38
```

Send the live UART the bytes `abX`, backspace (8), tab (9), `c` and LF (10). It writes `ab c` without a trailing newline. It accepts up to 32 nonzero bytes per line. An extra byte or backspace on an empty line returns Reject. LF writes the current line and resets its logical length. The next append clears stale output. The audit protocol can flush an unfinished line with EOF.

Three scans exercise different rules. An indexed loop clears the buffer. A reverse scan deletes the last live byte and returns immediately, preserving that deletion. A forward scan expands tabs inside the active prefix. This last scan reads its limit once, so decrementing the same variable in the body cannot shorten the visit count.

## Scan semantics and proof boundary

The [source checker](../../V/ArrayLoop.lean) and [IR evaluator](RV32/Eval.lean) use the same [bounded traversal](../../V/Scan.lean) for element scans. Its step receives an in-bounds address. The simulation theorem lifts a relation preserved by a single visit through a whole scan, provided both sides agree on termination. Arbitrary successor traversals use [a separate driver](../../V/Traversal.lean) because their next address can depend on the previous element.

The LLVM loop freezes its count before entry and advances an unsigned offset only on continuing paths. The [address calculation](RV32/Loop.lean) is shared between the emitter and a Lean word model. At a live comparison the model proves agreement with the source cursor, including reverse scans, and that the offset increment cannot wrap. For the allowed buffer sizes the four-byte displacement stays within the region and fits a positive signed offset. The proof assumes a live region. Correctness of each emitted instruction and preservation of the visit relation still need separate evidence.

LLVM can recognize a clearing loop and emit a call to `memset`. [The target implementation](memory.S) is a stackless byte loop. The linker discards it when unused. The editor illustrates why measured execution depends on what LLVM emits. Its longest measured call window was 560 instructions, while the source grant is 455 abstract steps.

## What happens at build time

1. [Library.loadBundle](../../V/Library.lean) keeps each source module with its defining scope. [Lower](RV32/Lower.lean) uses the ordinary checker and [pipe admission](../../V/Pipe.lean) on that same link. The compiler rejects insufficient grants, frames or cells. Two private helpers called `adjust` in the checksum example resolve to different definitions.
2. The [controller IR](RV32/IR.lean) records the checked entry allowance, kernel prices and slot numbers. Pure calls take words. An edit gets a single writable array. The router selects the owner to lend and returns a tagged pair. The saved index of a successful probe stays valid if the original offset variable is reassigned. `controller.vir` is a diagnostic dump.
3. The [interpreter](RV32/Eval.lean) and [LLVM emitter](RV32/LLVM.lean) consume the same IR. LLVM gets unsigned comparisons, wrapping arithmetic and guarded division and remainder. The emitter substitutes a safe divisor before evaluating a division by zero, then selects V's result. Entry and kernel prices are metadata on the generated functions. Inspection of `optimized.ll` shows which calls survived optimization.
4. [build.py](build.py) runs LLVM optimization, compiles the object and links the same controller object into two executables. [Boot code](boot.S) clears BSS and sets up the stack. The [linker script](virt.ld) confines the image to a 16 KiB region in QEMU RAM. [Board code](virt.c) provides the polling UART and test shutdown. A successful byte write provides no evidence that a physical actuator changed state.

## Target interface

`v_step(state, output, event)` takes disjoint aligned pointers to four initialized 32-bit state words and `width` initialized output words. Both buffers stay live across dispatches. Inputs are bytes or 256 for EOF. The return codes are 0 for Read, 1 for Write, 2 for Reject and 3 for End. The live driver skips rejected bytes. On Write it checks the length in state word zero and validates every output byte before sending any. The driver waits for UART readiness without a timeout.

`audit.elf` starts by sending the byte `V`. Request byte 0 is followed by an event. Request byte 1 takes an event and replacement values for both buffers. The reply contains the tag, all state and output words and a counter delta around the call. Request byte 2 returns the stack watermark and stops the VM. All fields after the request byte are little-endian 32-bit words. This test interface allows arbitrary initial states and belongs only in the audit image.

## Measurements and limits

The [replay](replay.py) compares the ordinary V handler, the IR interpreter and the audit image at every dispatch, including inactive words. It separately runs the live images against Python models. Changing just the LLVM turn-on threshold from 30 to 29 produces a disagreement on sample two. Other controls lower each budget by one, underprice a source contract and supply a valid V swap outside the target subset.

| LLVM 21, QEMU 10.2, RV32IM with Zicsr | Indicator | Checksum | Editor | Limbs |
| --- | ---: | ---: | ---: | ---: |
| Abstract steps per dispatch, upper bound | 88 | 75 | 455 | 164 |
| Dispatches compared | 525 | 513 | 321 | 70 |
| Live UART bytes compared | 22 | 1,024 | 81 | — |
| Live code bytes | 508 | 448 | 720 | 480 |
| Live BSS bytes | 24 | 24 | 144 | 52 |
| Live static frame sum in bytes | 32 | 32 | 64 | 32 |
| Observed audit `minstret` delta | 13–28 | 8–27 | 24–560 | 15–128 |

The indicator inputs cover the ten-sample session and EOF, then all 257 events from each lamp state. The other words have fixed sentinel values in those independent cases. The checksum stream covers every byte, 256 more seeded samples and EOF. The two private helpers exercise wrapping multiplication, zero divisors, eager selection and an offset that changes before a store.

The editor replay includes a full line, a refused byte, deletion and EOF. The arithmetic test seeds nine big-endian limbs and multiplies a limited suffix by 2³² − 1 with incoming carry. It changes the limit in the loop and forces early returns at different positions. The harness checks the results against Python integers through the audit interface.

Each image reserves 1,024 stack bytes. The build checks Clang's static stack reports for a single driver frame and a single controller frame, and rejects other report shapes. The editor audit build reported 80 bytes and touched at least 68 bytes of the stack pattern. Pattern scanning can miss untouched frame space. The instruction measurements use QEMU `-icount shift=0` and cover the call window, including argument setup and instrumentation. Startup, serial waits and device latency are outside that window. These are observations for this build. They establish neither a cycle bound nor a conversion from V steps.

The backend accepts two-buffer handlers with terminal branches, direct loans and fixed edits. All word and array helpers in the linked modules must lower, even unused ones. Element scans support either direction, word limits, early returns and multiply-add with carry. Indexed loops support direct cursor accesses and a positive word divisor. Computed addresses, swaps, nested repeats, buffer growth, general linear values, continuations and recovery remain outside the subset. V's proofs cover source admission. The lowering, LLVM toolchain and hardware interface are tested by comparison. No proof connects the ELF to the source yet, and target savings do not change source credits.
