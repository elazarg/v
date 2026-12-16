# Ambient-light indicator

The [V controller](../examples/io/indicator.vlib) reads one byte at a time from a host sensor feed and emits commands for a lamp. The supplied demo uses stdin and stdout. A hardware adapter can supply samples and apply complete command lines to a lamp.

Start the controller and lamp off. Each byte from 0 to 100 is a light reading in percent. A reading at or below 30 turns the lamp on. A reading at or above 45 turns it off. Readings from 31 to 44 keep the current state. This gap prevents repeated switching when readings fluctuate near either threshold.

| Input | Controller action |
| --- | --- |
| Reading that changes the state | Emit `1\n` for on or `0\n` for off. |
| Reading that leaves the state unchanged | Keep reading. |
| `0xfe` | Reset and emit `0\n`, even if the lamp is already off. |
| `0xff` | Emit `!\n`, which tells the adapter to turn the lamp off and report a sensor fault. The next valid reading can turn the lamp back on. |
| `0x65` through `0xfd` | Count one rejection and keep the current state. |
| EOF | Emit `0\n` if the lamp is on, then close. |

## Run the controller

From the repository root with a built executable, quote the dispatch budget and feed ten sample bytes to the controller.

```sh
v=.lake/build/bin/v
lib=examples/io/indicator.vlib
"$v" pipe "$lib" indicator --width 2 --quote
printf '\037\036\054\145\055\035\377\040\376\036' |
  "$v" pipe "$lib" indicator --width 2 --steps 82 --frames 2 --cells 8 --meter
```

The quote is `grant=82 frames=2 cells=8`. The run emits the lines `1`, `0`, `1`, `!`, `0`, `1`, `0` in order. The input crosses both thresholds, includes a rejected byte, reports a fault, issues a reset and ends while the lamp is on. The last `0` is the EOF command. With an output width of 1 the handler has no space for a complete command and rejects each input byte.

The same bytes appear in the [replay](../examples/io/indicator.replay). It waits once for input, splits the first on command around a wait and delays delivery of the final off command.

```sh
"$v" pipe "$lib" indicator --width 2 --steps 82 --frames 2 --cells 8 \
  --replay examples/io/indicator.replay --attempts 23 --output-limit 14 --meter
```

| Meter | Live | Replay |
| --- | ---: | ---: |
| Input bytes | 10 | 10 |
| Output bytes | 14 | 14 |
| Rejected bytes | 1 | 1 |
| Transport waits | 0 | 4 |
| Transport attempts | 18 | 23 |
| V steps spent | 785 | 785 |

The driver drains each command before reading the next byte. Reduce the replay to `--attempts 6` to stop midway through the first on command. Stdout contains only the byte `1`, with its newline still pending. A consumer should apply a command once it has the complete line. The EOF off command runs during normal input closure. Delivery and physical actuation depend on the host and adapter.

## Inspect startup and a fault

The [closed client](../examples/io/indicator.v) constructs the arrays, sends three events and drops both owners. Run `.lake/build/bin/v trace examples/io/indicator.v` to reproduce the [trace](../examples/io/indicator.out). Reading 30 turns the lamp on. Reading 40 leaves it on. The fault turns it off and produces the two bytes `[33, 10]`.

This client needs **nine cells during setup** because it grows the output array while the old block is still live. It uses eight once both arrays exist. Its wrapper takes a third frame to match the public exit. The pipe driver prepares fixed buffers directly and calls the two-frame handler.

## What V checks

The [pure helper](Language.md#returning-early-from-a-word-function) `nextCommand` has a six-step body limit. A fault can return after just three steps. The tag 256 is the host's EOF event. If the lamp is lit, the handler emits an off command. The driver closes the session once that final command drains.

The handler keeps its on/off state in the four-word state array and writes each command into a two-word output array. Those arrays and their headers occupy eight cells. The checked contract bounds every dispatch, including EOF and rejected input, by 82 steps and two frames and proves progress with zero additional free cells. The [pipe driver](Pipes.md) checks the budget before reading input. Transport waits consume attempts and leave the V step count unchanged. The dispatch bound covers V work, while host scheduling, I/O and physical actuation determine elapsed time.

```sh
"$v" check "$lib"
python3 -B tests/indicator.py "$v"
```

The [tests](../tests/indicator.py) compare live output with a Python model, exercise every possible byte from both lamp states and check that a live command arrives with stdin still open. They also cover EOF, a partial write, transport failure, output limits and rejection before input when a dispatch budget is too small.

## Run with a virtual lamp

The [experimental adapter](../experimental/device/README.md) connects the same V controller to a virtual sensor and lamp over a Unix socket.

```sh
python3 -B experimental/device/adapter.py --meter .lake/build/bin/v 31 30 44 101 45 29 0xff 32 0xfe 30
```

The lamp changes state only after a complete command. It starts off, discards a partial command on disconnect and turns off on transport failure. The adapter stages one sample and at most one unfinished command byte. The host supplies the socket buffers and timeouts.

## Run on emulated RISC-V

The [experimental RV32 backend](../experimental/rv32/README.md) compiles this same library to LLVM and links a freestanding ELF image with startup code and a polling UART driver. The live image accepts raw sensor bytes. It has no EOF signal. A second image exposes the state and output buffers for comparison with V, including EOF.

The test covers all 257 events from both lamp states and the ten-sample session with EOF. Each exit and every buffer word matched. The live UART image emitted the expected 22 bytes on a separate stream. The emulator runs the controller and UART. It does not model the physical lamp.

## What remains for a board

A board port needs a memory map, startup and drivers for its actual sensor and lamp, including a policy for a stalled output device. The emulator's 1,024-byte stack reservation and observed instruction counts provide a starting point for target measurements. Measure startup, stack use and time per event again on hardware. V cells, abstract frames and steps have no established conversion to bytes or processor cycles.
