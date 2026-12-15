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

In both runs the nine V calls, including EOF, need a cumulative 4,042 credits and return 3,056. Each call gets a fresh budget. The meter also reports `opening=2654`. That is the smallest single initial balance that would have funded these particular dispatches if each refund could pay for later calls. It can exceed total work because a caller has to supply a grant before getting a refund. A blocked attempt uses one transport attempt and makes no V call. A malformed record consumes both input bytes and computation.

- Set `--steps 2524` to see admission fail before reading input.
- Set `--output-limit 2` to refuse the whole three-byte write before any of it is emitted.
- Set `--attempts 8` in replay to stop after the first output byte and the second wait. Previously emitted bytes stay visible.

The two session limits are optional. An exhausted limit terminates the driver with an error. Neither limit specifies a time bound.

## Suspend while the writer is busy

The [line-numbering library](../examples/io/numbered.vlib) needs two writes to start each line. It writes the decimal prefix first. Who owns the first input byte while that prefix is only half written?

```sh
printf 'alpha\n\nlast\n' |
  .lake/build/bin/v pipe examples/io/numbered.vlib numbered \
    --resume resumeLine --cancel cancelLine \
    --width 12 --steps 446 --frames 2 --cells 19 --meter
```

The library uses the same linear cells as [a resumable array traversal](../examples/library/word-walk.vlib). The extra cell stores the byte and carries one credit for its eventual consumption. The host sees the two output-related arrays and an opaque owner.

```v
linear Deferred { Byte(cell); }

exits Action {
  Read(array, array);
  Write(array, array);
  Reject(array, array);
  End(array, array);
  More(array, (array, Deferred));
}
```

The library creates `Deferred` with `save`. A successful final flush passes the entire payload to `resumeLine`, which uses `take` to retrieve the byte and emits it. If a write fails or the driver hits a quota before that flush, `cancelLine` consumes the same payload and releases the byte without emitting it. V checks both functions. The [closed pool example](../examples/io/numbered.v) calls them through their public contracts without I/O.

Try the [binary replay](../examples/io/numbered.replay). It includes a NUL, an empty line and three waits.

```sh
.lake/build/bin/v pipe examples/io/numbered.vlib numbered \
  --resume resumeLine --cancel cancelLine \
  --width 12 --steps 446 --frames 2 --cells 19 --meter \
  --replay examples/io/numbered.replay --attempts 19 | od -An -tx1
```

| Attempts allowed | Visible output | Resumed | Cancelled | Peak held | Held at exit | Work | Opening balance |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | Just the digit `1` | 0 | 1 | 1 | 0 | 149 | 423 |
| 19 | All 14 bytes | 3 | 0 | 1 | 0 | 651 | 895 |

With three attempts the driver reports an error after cleanup. It cannot recall the digit the consumer already saw. The prefix, the delayed byte and the previous writes have distinct lifetimes.

The service needs room for up to ten digits, a colon and a space. It rejects bytes at widths below twelve and rejects new lines after line 4294967295. Only LF starts the next line. All other bytes pass through unchanged.

## The handler interface

Export an owning function and its public exit type. The driver matches public case names in any declaration order. A library can omit cases it never uses. The function takes its input owner and one word, a byte in 0…255 or EOF at 256.

- The owner starts with a four-word state array and an output array. It can be `(array, array)` or `(array, (array, workspace))`, where the workspace is an array or a product of arrays. Output and workspace arrays each have `--width` initialized words, from 1 to 65535. The driver initializes all words to zero.
- Ordinary exits carry the input owner at its original lengths and capacities. Only the output length in `state[0]` and the selected output words have a transport meaning.
- A `More` exit may carry a different owner. Its first two arrays must still be the state and output. Its optional third component can be a private linear value. Both `--resume` and `--cancel` must name public owning functions accepting exactly that payload with no word arguments. Resume returns the original exit type. Cancellation returns the ordinary input type. Both must be able to run with zero additional free cells.

| Exit | Driver action |
| --- | --- |
| `Read` | Read another byte. Requesting more input after EOF is an error. |
| `Write` | Validate and send the first `state[0]` words of output. Each must fit a byte. Read again after draining, or close at EOF. |
| `More` | Send a **nonempty** prefix. After draining, call resume before accepting another input. Resume may return `More` again. |
| `Reject` | Count a rejected record. Resume reading, or close at EOF. |
| `End` | Close immediately. |

The [deframer](../examples/io/deframe.vlib) owns framing and recovery. It collects a zero-delimited body, calls [decodeCobs](../examples/library/cobs.vlib) on that prefix, and concatenates successful payloads. A body longer than the workspace is discarded through its delimiter. A bare delimiter or an unfinished body at EOF counts as one rejection. The valid empty payload `01 00` emits nothing. Run `lake exe v trace examples/io/deframe.v` to see the same handler called through its published contract inside a pool.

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

[Admission](../V/Pipe.lean) uses the existing owning function's progress requirement and flow summary. All price coefficients are nonnegative, so a word bound of 256 covers every byte and EOF. The driver quotes follow-up calls at the maximum session footprint, over all private variants. The Lean theorem `V.Pipe.Entry.funded` proves dispatch is funded under those upper bounds for arguments, footprint and free cells. A summary covering all branches can overestimate a particular call.

`--steps` and `--frames` limit each dispatch, including resume and cancellation. The quote includes array headers and the inferred entry allowance. For the numbered example that is five state cells, thirteen output cells and one free cell for suspension. Optional `--cells` checks the quote before input and never enlarges the session. Protocol checks such as byte range and returned array shape happen at runtime.

[Session accounting](../V/PipeSession.lean) checks the incoming held balance against the owner's receipt. It proves that cumulative grants equal work plus returned and still-held credits. The [same credit composition rule](../V/Credit.lean) used within a function computes `opening` from the actual settled receipts. This retrospective minimum does not predict future input. Each blocked poll consumes an attempt, without spending V steps or consuming a saved cell.

The [host driver](../V/PipeDriver.lean) initializes buffers, reads, validates, copies and flushes data. Its CPU cost, staging memory and elapsed time are outside V's counters. The [byte tests](../tests/pipe.py) and [suspension tests](../tests/numbered.py) exercise live and replayed output, invalid data and cancellation. Functional correctness of the service, host control flow and OS behavior remain outside the dispatch proof.
