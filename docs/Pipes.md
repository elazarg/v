# Binary I/O with an owning handler

`v pipe` connects an ordinary V library function to stdin and stdout. The same function can run in a closed pool, on live bytes, or against a replay that decides when a read or write can make progress. This is an experimental host interface. The optional [recovery callback](#redirect-a-partial-write) receives two linear output capabilities.

See the [ambient-light indicator](Indicator.md) for a controller that keeps state between samples and handles reset, faults and shutdown.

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

## Redirect a partial write

The [recovery library](../examples/io/redirect.vlib) imports the line-numbering service unchanged. Its policy receives two opaque `sink` owners, the number of bytes already accepted **in this write**, and the number still pending. The first sink is active. To redirect, return the pair in the opposite order.

```v
exits Recovery {
  Retry(sink, sink);
  Stop(sink, sink);
}

own fn reroute(sink, sink, word sent, word remaining) returns Recovery
prove {
  grant <= 8, extra_cells <= 0, growth <= 0, frames <= 1;
  progress with 0 free_cells;
} {
  reorder (active, spare) to (spare, active);
  wrap Recovery.Retry;
}
```

The policy has no access to the stream data, saved byte or write cursor. `Retry` preserves the pending suffix and chooses the first returned sink for this and subsequent writes. A later policy call can switch back. `Stop` terminates the session with an error and calls cancellation if there is suspended work. Neither result rewinds the first destination.

Run two policies on the [same replay](../examples/io/redirect.replay). It delivers `A`, accepts the digit `1` from the line prefix, waits and reports a failed attempt with **zero additional bytes accepted**.

```sh
dir=$(mktemp -d)
for policy in reroute intact; do
  .lake/build/bin/v pipe examples/io/redirect.vlib numbered \
    --resume resumeLine --cancel cancelLine --width 12 \
    --steps 446 --frames 2 --cells 21 --meter \
    --recover "$policy" --alternate "$dir/$policy.alt" \
    --replay examples/io/redirect.replay > "$dir/$policy.out"
done
od -An -tx1 "$dir/reroute.alt"
```

The second command intentionally exits with a transport error. The alternate file for the first run contains `3a 20 41 0a`, the remaining colon and space followed by the delayed byte and newline.

| Policy | Stdout | Alternate bytes | Resumed | Cancelled | V work | Held at exit |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `reroute` | `1` | 4 | 1 | 0 | 245 | 0 |
| `intact` | `1` | 0 | 0 | 1 | 152 | 0 |

`intact` calls `reroute` only when `sent == 0`. Its guarantee concerns one write. A line can contain several writes. Both runs require the same opening balance of 423. The two sink handles increase the session footprint from 19 to 21 cells. The driver prices the recovery callback before reading input, including on sessions that never use it. The pair gets zero free cells and no access to the suspended owner's credit.

For live input, give stdout a finite allowance. The first four bytes go to stdout. The next write attempt on that sink makes zero progress and lets the policy decide what happens next.

```sh
printf 'alpha\nbeta\n' |
  .lake/build/bin/v pipe examples/io/redirect.vlib numbered \
    --resume resumeLine --cancel cancelLine --width 12 --steps 446 --frames 2 \
    --recover reroute --alternate "$dir/overflow" --primary-limit 4 --meter
```

- `--alternate FILE` creates a new file exclusively after admission. Existing paths fail before stdin is read. `--quote` creates no files. The host supplies both capabilities and closes the file on exit.
- `--primary-limit N` limits stdout across the session and can split a write. It never resets on a switch. `--output-limit N` applies to both destinations together and aborts before a write that would exceed the total. A policy cannot bypass the total limit.
- `--attempts N` also bounds retries. A policy returning the same depleted sink repeatedly can otherwise continue indefinitely. Recovery itself consumes a V dispatch. A failed transport attempt consumes one attempt and transfers no bytes.
- An OS write or flush exception can leave the delivered length unknown. The driver terminates and cancels suspended work instead of replaying uncertain bytes. The meter counts confirmed writes. There is no atomic delivery guarantee across destinations.

With `--meter`, a protocol error after a dispatch reports the consumed input and the completed call, even if the returned buffers have the wrong shape. Once a resume returns ordinary buffers it has consumed the suspension. A failed buffer check cannot cancel that same suspension again. A malformed `More` still carries a live owner, so the driver cancels it and includes the cleanup receipt.

## Replay protocol

Supply one event per line with `--replay FILE`. Replay replaces stdin and still writes accepted bytes to stdout.

| Event | Meaning |
| --- | --- |
| `read HH` | Deliver one byte as two hex digits. |
| `end` | Deliver EOF. |
| `write N` | Accept up to N pending bytes, with N positive. |
| `wait` | Block the current read or write attempt, retaining its state. |
| `error` | Fail the current attempt with zero bytes transferred. A configured recovery callback handles write failures. Read failures and unhandled errors terminate the session. |

The driver rejects reads during a pending write, writes with no pending output, events after close and incomplete schedules. Live I/O uses blocking reads and flushed writes. Short writes and stalls are modeled in replay. V code cannot open arbitrary files, poll OS readiness or create sockets.

## What is checked?

[Admission](../V/Pipe.lean) uses the existing owning function's progress requirement and flow summary. All price coefficients are nonnegative, so a word bound of 256 covers every byte and EOF. The driver quotes follow-up calls at the maximum session footprint, over all private variants. The Lean theorem `V.Pipe.Entry.funded` proves dispatch is funded under those upper bounds for arguments, footprint and free cells. A summary covering all branches can overestimate a particular call.

`--steps` and `--frames` limit each dispatch, including resume, cancellation and recovery. The quote includes array headers and the inferred entry allowance. For the numbered example that is five state cells, thirteen output cells and one free cell for suspension. Optional `--cells` checks the quote before input and never enlarges the session. Protocol checks such as byte range and returned array shape happen at runtime.

[Session accounting](../V/PipeSession.lean) checks the incoming held balance against the owner's receipt. It proves that cumulative grants equal work plus returned and still-held credits. The [same credit composition rule](../V/Credit.lean) used within a function computes `opening` from the actual settled receipts. This retrospective minimum does not predict future input. Each blocked poll consumes an attempt, without spending V steps or consuming a saved cell.

[Routing](../V/PipeRecovery.lean) checks that both original sink identities come back. For the isolated `reroute` declaration, [Lean proves that the keys survive](Verification.md#follow-two-sink-keys) every successful dispatch. The same proof file gives a handwritten counterexample that meets its resource bounds and returns two copies of the first key. The host still validates every callback. `Session.retry_preserves` proves that redirection keeps the pending request, owner and EOF state. `Pending.partition` proves that the accepted slice and the remaining suffix reconstruct the bytes pending before that acceptance. The [redirect tests](../tests/redirect.py) check every split of a binary sample, a second switch back, recovery during both ordinary and suspended writes, and rejection of forged handles.

The [host driver](../V/PipeDriver.lean) initializes buffers, reads, validates, copies and flushes data. Its CPU cost, staging memory and elapsed time are outside V's counters. The [byte tests](../tests/pipe.py) and [suspension tests](../tests/numbered.py) exercise live and replayed output, invalid data and cancellation. Functional correctness of the service, host control flow and OS behavior remain outside the dispatch proof.
