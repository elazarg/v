# Start here · Can we afford to retry?

A device has sent sample `31` in packet `42`. The log already holds `[11, 23]`. We want to remove the packet ID from the pending list only once its sample reaches the log. What happens when growing the log fails?

Run these from the repository root with Lean and Lake installed.

```sh
lake build
lake exe v check examples/library/ingest.vlib
lake exe v explore examples/library/ingest.v --cells 8,9,11
```

`check` prints the resource bounds for the library functions. `explore` runs the pool in `ingest.v`, which imports `ingest.vlib` by a path relative to the pool file. Use `trace` on that same client for the complete ledger of one run.

Each run starts with the same data. Look at the two final `drop` lines in each block. They show the contents of the arrays as the pool releases them.

| Pool cells | What happens | Final log | Pending IDs | Total work |
| ---: | --- | --- | --- | ---: |
| 8 | Both attempts are refused | `[11, 23]` | `[42]` | 46 |
| 9 | Retry succeeds | `[11, 23, 31]` | `[]` | 55 |
| 11 | First attempt succeeds | `[11, 23, 31]` | `[]` | 46 |

The smallest and largest pools spend exactly the same amount. Only one delivers the sample. The [behavior tests](../tests/ingest.py) check the data alongside the resource receipts.

## Follow the sample

Read [the library](library/ingest.vlib) and [the caller](library/ingest.v) together. There are three decisions.

1. **Can the log grow?** `appendReading` borrows a mutable array. It runs `try reserve log else return;` before pushing. On refusal it leaves the original log intact.
2. **Who owns the pending ID?** `submitReading` takes both arrays. It passes the first to `tryReading`, which lends it to the array helper. The wrapper edits the second only on `ok`. Both exits return the pair.
3. **Is retry worthwhile?** The pool can discard the decode buffer and try once more if the ID is still pending.

```v
own fn submitReading(array, array, word sample) returns (array, array) {
  first { call contract tryReading(sample); }
  match first {
    ok { second { trim 1; match { ok {} short {} } } }
    full {}
  }
}
```

`call contract` checks the wrapper against the published budgets of `tryReading`. Look for `on full extra_cells <= 0, growth <= 0;` in the library. The refused attempt needs no extra storage. It still spends credits.

## Read the receipt

Focus on the middle run. Seven of nine cells are occupied. Growing the log requires a four-cell replacement while the old allocation is still live. Dropping the decode buffer frees two cells.

```text
  call submitReading need=12 spent=9 returned=3
  if 1 == 1 -> true
  drop decode length=1 capacity=1 words=[99]
  call submitReading need=18 spent=18 returned=0
```

Why doesn't the first call say `full`? The wrapper already handled that exit in `match first`. The pool sees the returned arrays. Its `if` tests whether the pending list still contains one ID.

| Attempt | Free cells before call | Credits needed | Spent | Returned | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| First | 2 | 12 | 9 | 3 | Packet 42 stays pending |
| After dropping the decode buffer | 4 | 18 | 18 | 0 | Sample 31 is appended and the pending list empties |

The pool spends 55 steps in total, including setup, a final heartbeat and cleanup. With no overrides, the file specifies nine cells. Check it, inspect the [full trace](library/ingest.out) and find the smallest opening draw that covers this schedule.

```sh
lake exe v check examples/library/ingest.v
lake exe v trace examples/library/ingest.v
lake exe v funding examples/library/ingest.v
```

## Change the program

Copy the client and its library to try an edit.

```sh
trial=$(mktemp -d)
cp examples/library/ingest.v examples/library/ingest.vlib "$trial/"
```

In the copy of `ingest.v`, move `drop decode;` below the retry in the `if` arm. Predict what happens with nine cells, then run `lake exe v explore "$trial/ingest.v" --cells 9`.

<details>
<summary>Why did the program get cheaper?</summary>

Both attempts now see only two free cells. Both are refused. Work falls from 55 to 46 steps and packet 42 stays pending. The edited program still passes the resource checks. To test delivery, check the final log and pending list too.

</details>

Move the line back before continuing.

## Break two different promises

**Underfund the caller.** The next command deliberately exits with status 1. It still shows both cases.

```sh
lake exe v explore examples/library/ingest.v --draw 54,55
```

With 54 credits V rejects the schedule before execution. The heartbeat at `call relayReading` on line 29 needs 13 free steps and the caller can guarantee only 12. With 55 the program runs, including the first, refused allocation.

**Promise too much in the library.** In the library copy, change the grant from `capacity + 14` to `capacity + 7`. Run `lake exe v check` on the client copy. The error points into `ingest.vlib` at the declaration of `tryReading`. The checker needs `capacity + 8` to certify the function for all inputs. Raise the grant to that value and check again. More credits in the pool alone cannot fix this declaration.

## Where to go next

- [Try six algorithms](Algorithms.md) including a running median, a minimum spanning forest and approximate search with a temporary row.
- [Keep two tickets together](library/paired-booking.vlib) and [check the space left between writes](../docs/Ownership.md#checkpoints). Try `lake exe v explore examples/library/paired-booking.v --cells 4,6,7`. With six cells the first allocation survives cancellation, and both arrays are still empty.
- [Swap two change detectors](../trials/12-changes/REPORT.md) under one client. Watch their writes run in opposite orders, compare refunds and try a provider that meets the budget while getting the data wrong.
- [Update a journal index](library/journal-index.vlib) with the word returned by a successful append. [Compare five and six cells](../docs/Ownership.md#using-a-word-only-on-success) to see how refusal differs from returning zero.
- [Capture a batch of samples](library/sample-capture.v) and [compare the returned checksum with a refusal](../docs/Ownership.md#returning-a-word-from-a-stream).
- [Keep a reservation across calls](library/booking.v) and prove how much room survives cancellation.
- [Pause after each reading](library/segmented-delta.v) and [compose four steps](library/delta-block.v) using two reusable cells.
- [Compare the same request across four calling conventions](../docs/Interactions.md#following-a-refusal-across-calls), or browse the [programming guide](../docs/Guide.md).
