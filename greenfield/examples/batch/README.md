# Two reservation orders

A successful booking reserves three records and two offsets. A ticket
owns the right to fill one reserved suffix. A batch keeps both tickets
together until the caller publishes or abandons the booking.

- `ticket.vlib` publishes the width as `room`. The promise
  `ensures a.left.room >= n` holds when `claim` takes the left arm.
  Releasing a ticket leaves at least that much spare capacity.
- `batch.vlib` names the two rooms `records` and `offsets`. Its `abandon`
  procedure promises both amounts as spare capacity on the returned arrays.
- `records-first.vlib` and `offsets-first.vlib` export the same batch
  operations. A client sees the two public amounts. The individual
  tickets and their representation stay private.
- [`recover.vlib`](recover.vlib) proves a retry after a **complete**
  booking. `reopen` promises the left exit when `job.offsets >= 2`.
  Abandoning a completed booking always leaves that much room.
  The [postconditions guide](../../Postconditions.md#proving-a-retry)
  explains how the nested result distinguishes this guarantee from
  failure of the original booking.

Run these from `greenfield/` after `lake build v2`.

```sh
v2=.lake/build/bin/v2
b=examples/batch
"$v2" check "$b/records-first.vlib" --against "$b/offsets-first.vlib"
"$v2" check "$b/recover.vlib"
"$v2" check "$b/publish.v2"
"$v2" explore "$b/retry.v2" 2
"$v2" relink "$b/retry.v2" "$b/offsets-first.vlib" "$b/records-first.vlib"
```

The last command should fail at five cells. The `retry.v2` client
also tries to write two offsets after a **failed** booking. It
abandons any complete booking first. Both arrays keep
their backing blocks after cancellation. This changes the outcome
depending on which reservation succeeded first.

| Cells | Offsets first | Records first |
| ---: | --- | --- |
| 2–3 | `[]` | `[]` |
| 4 | `[42,42]` | `[42,42]` |
| 5–6 | `[42,42]` | `[]` |
| 7 and up | `[42,42]` | `[42,42]` |

At five cells two headers leave three free cells. Taking those three
for the records and then canceling leaves all three attached to the
empty records array. The index cannot grow. At four cells the records
reservation fails immediately and the two remaining cells are enough
for the index.

`early.v2` drops the records before retry. The same two offsets are then
guaranteed from three cells up with either provider.

```sh
"$v2" relink "$b/early.v2" "$b/records-first.vlib" "$b/offsets-first.vlib"
```

## Reopening a successful booking

[`recover.v2`](recover.v2) uses the guaranteed retry only after a
successful booking. The first command checks portable admission. The
second checks the concrete delivery claim with the other provider.
The last finds the minimum storage for a smaller draw.

```sh
"$v2" portable "$b/recover.v2"
"$v2" relink "$b/recover.v2" "$b/offsets-first.vlib" "$b/records-first.vlib"
"$v2" require "$b/recover.v2" 26 4 --drops - 42,42
```

Both providers satisfy the declared budget and delivery. The original
can deliver the same result with 26 steps and seven cells.
