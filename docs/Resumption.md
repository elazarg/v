# What a yield promises

A yield hands the caller a linear owner. Its type names the procedures
for the next turn and for cancellation. Its current size determines a
sufficient budget for either operation. The caller can inspect both
prices before giving up the owner.

The [drain library](../examples/lib/drain.vlib) removes one word at a time
from the end of an array.

```v
linear Drain = array resume takeLast cancel stop;
```

The `takeLast` procedure consumes one `Drain` and returns
`((saved, Drain) | array)`. The left arm yields a word and a successor.
The right arm returns the empty array and finishes. Calling `stop`
returns the unconsumed prefix. No call frame stays live between turns.

## Inspect a turn

Run from the repository root after `lake build`.

```sh
v=.lake/build/bin/v
"$v" next examples/lib/drain.vlib Drain 3
"$v" next examples/lib/drain.vlib Drain 2
"$v" trace examples/drain.v
```

| Current logical size | Resume steps / cells / frames | Cancel steps / cells / frames |
| ---: | ---: | ---: |
| 3 | 11 / 7 / 1 | 4 / 6 / 1 |
| 2 | 10 / 5 / 1 | 3 / 4 / 1 |

The [client](../examples/drain.v) starts with `[10,20,30]`. Its first
resume returns 30 and a smaller handle. The caller unpacks both, records
30 and checks the successor against a smaller allowance.

```v
if fits resume job steps 10 cells 5 frames 1 {
  resume(job);
  match job {
    left {
      unpack job as value job;
      push seen value;
      drop value;
      cancel(job);
    }
    right {}
  }
} else {
  cancel(job);
}
```

The successor fits. The client receives 20, cancels and recovers
`[10]`. With only nine steps in the test, it would cancel earlier
and recover `[10,20]`. The enclosing pool's delivery claim would then
need to change.

## What the budget covers

The test compares a **proposed allowance** with the public bill for
this handle. The three limits are nonnegative literals. It preserves
the handle in either branch. Use `if fits cancel job steps S cells C
frames F` to ask the same question about cancellation.

- The quote includes dispatch and all callee work. Cells and frames
  are additional to the suspended state and the caller's own context.
  Charge the test, argument expressions and continuation separately.
- A positive answer means the offer covers the public bill.
  In the [dispatch model](../V/Next.lean) this buys admission for every
  permitted word argument list and implementation of that signature.
  A negative answer means the public ceiling exceeds the offer.
  A concrete call might still be cheaper.
- Testing a price neither reads the pool's current balance nor reserves
  funds. The enclosing pool still has to pay for every call. A yield
  settles its own receipt. The next turn needs a fresh grant. Any held
  credit stays with its owner until an operation spends or releases it.
- An admitted call can return any declared exit consistent with its
  [postconditions](Postconditions.md). Use a progress clause to require
  an exit and a pool's `delivers` clause for exact data.

The size index counts initialized array words and pending slots.
Products sum the sizes and a choice counts the active payload. Saved
words contribute storage but have logical size zero. The command
`next FILE TYPE N` takes a size or an upper bound on it. The in-program
test uses the actual size of the one owner, including inside an opaque
representation. This makes facts about the size observable to clients.

## Declaring a protocol

Put `resume NAME cancel NAME` after the representation and any public
measures on a `linear` declaration. Both names must refer to distinct
procedures defined with the type. Export or re-export both with it.

- Resume takes the owner first, then zero or more words. Its results
  choose the next state. A successor can have another nominal type,
  with its own price, arguments and operations.
- Cancel takes just the owner. The checker rejects its handle type
  anywhere in a result, including inside a pair, choice or another
  sealed type. A cancel method may return other owners. Its signature
  alone promises neither resource cleanup nor permanent inability to
  create a fresh handle.
- `resume(job, 0);` and `cancel(job);` use ordinary procedure call
  elaboration, including optional `as (...)` renaming. Each consumes
  the original handle exactly once. `cancel job;` still closes a raw
  pending reservation.
- [Replacement](Modules.md#checking-replacement) must preserve the
  method bindings, signatures and promises. A cheaper implementation
  can change a fit test when source is rebuilt. A compiled client's
  test keeps the original public threshold. The
  [replacement law](../tests/laws.py) changes just the advertised ceiling.
  The rebuilt client takes a second turn and delivers `[30,20]` instead
  of `[30]`. The library passes `--against` and the client's earlier
  delivery claim fails `relink`.

Suspension is explicit. A library packages its live state in an owner
and returns. The [delta encoder](../examples/lib/segmented-delta.vlib)
keeps two saved words and an array between calls and accepts a reset
bit on each turn. Its completed state is private. The drain example
makes completion visible to the caller.

## Proofs

[Bill.threshold_iff](../V/Threshold.lean) proves that the three budget
comparisons reduce to one size threshold. The compiler finds it by
binary search. [Next.test_run](../V/NextTest.lean) proves the four-step
test returns the original handle in the correct branch.

[Next.test_invoke and Next.invoke_eq_dispatch](../V/Next.lean) connect
the test to the [linked procedure call](../V/Pool.lean) on this handle
and its packed arguments. The call has the same admission result as
`Next.dispatch`, including under provider replacement. A positive test
establishes admission, the declared exit facts and the receipt. Resolving
the procedure name and packing the arguments from source remain
[elaboration assumptions](Verification.md#proof-boundaries).

`Next.Receipt.yield_bound_of` and `resume_of` cover a
successor inside a returned pair or active choice. Even before the
first turn, the current size plus the advertised growth bounds the
size for pricing a possible successor. The returned handle can give
a tighter price.
