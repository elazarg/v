# Can a ticket change representation?

Run `python3 -B experimental/modularity/replay.py` from the repository root.
An optional argument selects an existing V executable. The replay copies each
provider into a separate temporary directory with the same adapter and clients.
It removes the adapter’s export list to reproduce the original open boundary.
[The new regression](../../tests/exports.py) also runs the sealed version.

[Booking](../../examples/library/booking.vlib) keeps a pending reservation until
release. [The alternative](../../tests/modules/provider.vlib) cancels immediately and stores the
array. Its `Ticket.width` measures spare slots, which can exceed the requested
width. Both prove the same lower bounds. Their printed summaries coincide.
The default `--against` check rejects the payload change. A second check accepts
the named resource promises of both operations across these layouts.

```sh
.lake/build/bin/v check tests/modules/provider.vlib --against examples/library/booking.vlib --opaque order releaseTicket
```

[Opaque comparison](../../V/OpaqueReplacement.lean) resolves the reference
measure names in each type environment. The [test](../../tests/opaque.py)
also moves `width` behind a second private constructor, with a larger common
budget for the extra wrap and match. The release still forwards that lower
bound to the array. [Implements.retry](../../V/OpaqueContract.lean) proves the
original request fits after a funded release under the two measure premises.

[The adapter](../../examples/library/prepare.vlib) specializes `prepare` against each provider. It
matches public `Attempt` exits and composes the two measure guarantees without
opening a ticket. Its own ports contain only arrays and the public exits of
`Room`. V verifies `--against` for `prepare` across these builds. The unchanged
[client](../../examples/library/booking.v) uses its spare guarantee for a retry. Both runs match the
[booking trace](../../examples/library/booking.out). This tests one schedule.
The proof at this boundary covers resources and progress. It says nothing
about equality of returned data or exchanging live tickets between builds.

## What a caller can still observe

| Pool | Pending ticket | Early cancellation |
| --- | --- | --- |
| [Split calls](../../tests/modules/probe.v), draw 16 | `order` leaves 3 credits held | `order` leaves 0 held |
| Same, draw 15 | `recover` needs 4 free, sees 3 | Completes with 0 free |
| [Adapter call](funding.v), draw 23 | `prepare` requests 19, spends 12 | Requests 14, spends 12 |
| Same, draw 21 | Only 18 available, rejected | Succeeds |

The last pool spends three credits before `prepare`. Drawing 23 funds the
published grant of `1 + 8 + 11 = 20` in full. Drawing 21 relies on a cheaper
implementation. Recheck the pool after a swap.

## Limits of the boundary

* Renaming `Ready`, weakening progress or dropping either measure guarantee
  breaks the adapter. Reordering public `Room` tags breaks its comparison.
  Renaming `width` consistently passes the adapter comparison but breaks a
  client that names `input.width`.
* Without an export list, importing the adapter exposes the underlying functions transitively.
  [The split pool](../../tests/modules/probe.v) calls them. Matching or forging a ticket fails.
  A new provider helper called `install` passes the adapter comparison and
  collides with the client's function. The adapter now uses
  `export Room, prepare;`. With that line restored the collision disappears,
  and the split pool needs a direct import of the provider.
* [Exact replacement](../../V/Replacement.lean) requires equal resolved ports.
  The opaque check verifies each operation against the same named contract.
  Rebuild the client with the selected provider. Each live ticket must be
  consumed within the same build. Only the adapter also has a common
  concrete port type across these two implementations.
