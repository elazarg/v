# Binary I/O with an owning handler

`v pipe` connects an ordinary V library function to stdin and stdout. The same function can run in a closed pool, on live bytes, or against a replay that decides when a read or write can make progress. This is an experimental host interface. It adds no V keywords.

## Follow one record

After `lake build`, run these commands from the repository root. Use the executable directly to keep build messages out of the byte stream.

```sh
v=.lake/build/bin/v
lib=examples/io/deframe.vlib
"$v" pipe "$lib" deframe --width 8 --quote
printf '\002A\002B\000\004\377\000' |
  "$v" pipe "$lib" deframe --width 8 --steps 2525 --frames 2 --meter |
  od -An -tx1
```

The quote is `grant=2525 frames=2 cells=23`. The first five bytes encode `A`, a zero byte and `B`. The second record promises three data bytes and supplies only one. The [handler](../examples/io/deframe.vlib) rejects it. Stdout holds just `41 00 42`. The meter goes to stderr.

Now use the [recorded schedule](../examples/io/backpressure.replay). The reader waits once. The writer accepts one byte, waits once, then accepts two more.

```sh
"$v" pipe "$lib" deframe --width 8 --steps 2525 --frames 2 \
  --attempts 13 --output-limit 3 --replay examples/io/backpressure.replay --meter |
  od -An -tx1
```

| Meter | Live | Replay |
| --- | ---: | ---: |
| Input bytes | 8 | 8 |
| Output bytes | 3 | 3 |
| Rejected records | 1 | 1 |
| Blocked attempts | 0 | 2 |
| Transport attempts | 10 | 13 |
| V steps spent | 986 | 986 |

In both runs the nine V calls, including EOF, need a cumulative 4,042 credits and return 3,056. Each call gets a fresh budget. A blocked attempt uses one transport attempt and makes no V call. A malformed record consumes both input bytes and computation.

- Set `--steps 2524` to see admission fail before reading input.
- Set `--output-limit 2` to refuse the whole three-byte write before any of it is emitted.
- Set `--attempts 8` in replay to stop after the first output byte and the second wait. Previously emitted bytes stay visible.

The two session limits are optional. An exhausted limit terminates the driver with an error. Neither limit specifies a time bound.

## The handler interface

Export an owning function and its public exit type. Choose their names freely. This first interface requires the following cases in order, each returning the three arrays.

```v
exits Action {
  Read(array, (array, array));
  Write(array, (array, array));
  Reject(array, (array, array));
  End(array, (array, array));
}
```

The [deframer](../examples/io/deframe.vlib) declares `own fn deframe(array, (array, array), word event) returns Action`. Its inputs are `(state, (output, workspace))` and a byte in 0…255 or EOF at 256. The host starts all words at zero. State has four words. Output and workspace each have `--width` initialized words, from 1 to 65535. The three headers bring the total to `7 + 2*width` cells. Each call receives zero free cells and must return the three buffers at their original lengths and capacities.

| Exit | Driver action |
| --- | --- |
| `Read` | Read the next byte. Requesting more input after EOF is an error. |
| `Write` | Validate and send the first `state[0]` words of output. Each must fit a byte. Resume reading only after the last byte drains. A write at EOF drains and closes. |
| `Reject` | Count a rejected record. Resume reading, or close at EOF. |
| `End` | Close immediately. |

The handler owns framing and recovery. It collects a zero-delimited body, calls [decodeCobs](../examples/library/cobs.vlib) on that prefix, and concatenates successful payloads. A body longer than the workspace is discarded through its delimiter. A bare delimiter or an unfinished body at EOF counts as one rejection. The valid empty payload `01 00` emits nothing. Run `lake exe v trace examples/io/deframe.v` to see the same handler called through its published contract inside a pool.

## Replay protocol

Supply one event per line with `--replay FILE`. Replay replaces stdin and still writes accepted bytes to stdout.

| Event | Meaning |
| --- | --- |
| `read HH` | Deliver one byte as two hex digits. |
| `end` | Deliver EOF. |
| `write N` | Accept up to N pending bytes, with N positive. |
| `wait` | Block the current read or write attempt, retaining its state. |
| `error` | Fail the current transport attempt and terminate. |

The driver rejects reads during a pending write, writes with no pending output, events after close and incomplete schedules. Live I/O uses blocking reads and flushed writes. Short writes and stalls are modeled in replay. There is no OS readiness poll, file handle or socket API in V yet.

## What is checked?

[Admission](../V/Pipe.lean) links the ordinary owner, requires progress without extra allocation, and takes the maximum of the inferred grant and depth over all 257 input events. The Lean theorem `V.Pipe.funded` shows that the quoted limits suffice for dispatch on any state with that shape. It uses the existing ownership receipt proof. [Session transitions](../V/PipeSession.lean) retain a proof of the shape on successful returns, balance the cumulative receipts and bound each output cursor advance. Protocol violations such as a non-byte output are detected at runtime.

The [host driver](../V/PipeDriver.lean) allocates the initial buffers, reads, validates, copies and flushes data. Its CPU cost, staging memory and elapsed time are outside V's counters. The [tests](../tests/pipe.py) compare live and replayed bytes, check output before EOF, exercise an unrelated byte inverter, and test errors both before and after partial output. They provide evidence of functional behavior. They do not prove the codec or OS implementation correct.
