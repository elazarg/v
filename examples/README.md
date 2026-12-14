# Start here · Can we afford to retry?

A device has sent sample `31` in packet `42`. The log already holds `[11, 23]`. We want to remove the packet ID from the pending list only once its sample reaches the log. What happens when growing the log fails?

Run these from the repository root with Lean and Lake installed.

```sh
lake build
lake exe v check examples/library/ingest.v
lake exe v trace examples/library/ingest.v
lake exe v funding examples/library/ingest.v
```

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

Seven of nine cells are occupied. Growing the log requires a four-cell replacement while the old allocation is still live. The [trace](library/ingest.out) shows both calls to `submitReading`.

| Attempt | Free cells before call | Credits needed | Spent | Returned | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| First | 2 | 12 | 9 | 3 | Packet 42 stays pending |
| After dropping the decode buffer | 4 | 18 | 18 | 0 | Sample 31 is appended and the pending list empties |

The pool spends 55 steps in total, including setup, a final heartbeat and cleanup. The `funding` command reports the smallest opening draw that covers this schedule.

## Change one number

Copy [ingest.v](library/ingest.v) and [ingest.vlib](library/ingest.vlib) into the same directory. Change only the pool's cell limit in the first line, then run `trace` on the copy. Look at each array's contents on its `drop` line.

| Pool cells | What happens | Final log | Pending IDs | Total work |
| ---: | --- | --- | --- | ---: |
| 8 | Both attempts are refused | `[11, 23]` | `[42]` | 46 |
| 9 | Retry succeeds | `[11, 23, 31]` | `[]` | 55 |
| 11 | First attempt succeeds | `[11, 23, 31]` | `[]` | 46 |

The smallest and largest pools spend exactly the same amount. Only one delivers the sample. The [behavior tests](../tests/ingest.py) check the data alongside the resource receipts.

Restore nine cells and try each of these changes separately.

- Change `draw 128;` to `draw 54;`. The pool fails preflight because one operation needs 13 free steps with only 12 available. A draw of 55 works.
- In the library, change the grant from `capacity + 14` to `capacity + 7`. The checker needs `capacity + 8` to certify `tryReading` for all inputs. More credits in this pool cannot fix that declaration.

## Where to go next

- [Keep a reservation across calls](library/booking.v) and prove how much room survives cancellation.
- [Pause after each reading](library/segmented-delta.v) and [compose four steps](library/delta-block.v) using two reusable cells.
- [Compare the same request across four calling conventions](../docs/Interactions.md#following-a-refusal-across-calls), or browse the [programming guide](../docs/Guide.md).
