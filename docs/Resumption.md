# What a yield promises

A yield hands the caller a linear owner. Its type names the procedures
for the next turn and for cancellation. Its current size determines a
sufficient budget for either operation. The caller can inspect both
prices before giving up the owner.

The [drain library](../examples/lib/drain.vlib) removes one word at a time
from the end of an array.

```v
linear Drain = array measure remaining = length resume takeLast cancel stop;
```

The `takeLast` procedure consumes one `Drain` and returns
`((saved, Drain) | array)`. The left arm yields a word and a successor.
The right arm returns the empty array and finishes. Calling `stop`
returns the unconsumed prefix. No call frame stays live between turns.

## Prove two yields

The public measure `remaining` counts initialized words. A client can use
it in contracts while the array stays sealed. The clause
`ensures data.remaining == data.length` on `start` fixes its initial value.
Each resume then promises

```v
ensures job.left when job.remaining >= 1
ensures job.right when job.remaining <= 0
ensures job.left.second.remaining == job.remaining - 1
ensures job.right.length >= job.remaining
ensures job.right.length <= 0
```

With at least two words on entry, the first turn must yield. The second
field of that yield is a successor with exactly one fewer word. It has
at least one word, so its next turn must yield too. At zero the drain
must finish with an empty array. A caller starting with one word therefore
gets one yield and then completion, provided it funds both turns.

The [two-turn client](../examples/lib/drain-two.vlib) appends each yield to `seen`
and tags it left after the second yield. It cancels the successor to
recover the prefix. If a turn finishes early, the client tags `seen`
right and keeps the array returned by that turn. The checker proves

```v
ensures seen.left when job.remaining >= 2
ensures seen.right when job.remaining <= 1
ensures seen.left.length == seen.length + 2
ensures seen.right.length >= seen.length
ensures seen.right.length <= seen.length + 1
ensures job.length == job.remaining - 2
```

The last clause fixes the prefix length on every exit. Subtraction
stops at zero, so an early completion leaves no words. The proof uses
the completion bounds and the promise that cancellation returns exactly
the remaining length. Weakening the successor's lower bound to
`job.remaining - 2` breaks the two-yield proof. Dropping its upper bound
would let the provider put the popped word back and repeat it each turn.
The completion guard also matters. Without it, a provider could yield a
dummy word forever at zero while meeting both successor bounds.

Run `python3 -B tests/drain.py` to check these dependencies and verify the
actual words and prefix for input lengths zero through three. The test
also tries a provider that yields zeros. It satisfies all the length and
progress clauses, but fails the check on the delivered words.

## Pair two readers

The LAS Duet experiment asks whether two independently suspended
readers can act as one. [Duet](../examples/lib/duet.vlib) packages
both owners and forwards their remaining lengths.

```v
linear Duet = (Drain, Drain)
  measure aCount = first.remaining
  measure bCount = second.remaining
  resume stepPair cancel stopPair;
```

A turn yields two words and another Duet, or returns both arrays. The
left reader goes first. With two empty readers the left completion tag
wins. If the right reader finishes after the left yields, Duet cancels
the left successor and pushes back the unmatched word. Cancellation
between turns returns both remaining prefixes.

The [example](../examples/duet.v) pairs 20 with 30, then encounters the
end of the right input. It returns `[10]`, `[]` and the observed pair
`[20,30]`. Replacing the push back with a push of zero preserves the
length contracts. Relinking detects that the first output becomes `[0]`.

```sh
.lake/build/bin/v check examples/duet.v
.lake/build/bin/v check examples/lib/primed.vlib
python3 -B tests/duet.py
```

The [caller](../examples/lib/primed.vlib) pushes a word on each input.
V proves `ensures job.left` from the published [bounds](Postconditions.md)
on the two completion exits. Lean additionally proves which words are
returned and what remains, by [composing the three libraries](Lean.md#compose-procedure-laws).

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

## Counting funded resumes

The [encoder proof](../Proofs/Encoder.lean) gives an exact count for
any sequence of reset words. After a successful `start` on a buffer of
length `n`, the handle is in its completed branch after `k` resumes
exactly when

```text
max 1 (n % 2^32) ≤ k
```

The V guard reads the length as a 32-bit word. For an input of four
words, four turns suffice. The [sample client](../examples/segmented-delta.v)
also tries a fifth. An empty input starts with an active cursor and
needs one turn to signal completion. Completion remains private. The
proof leaves the values of the encoded words unspecified.

[`Next.dispatchAll`](../V/Proof/Dispatch.lean) supplies a fresh allowance
at the current handle's quote for each call. It applies when a method
returns exactly one handle of the same type. `dispatchAll_induct`
lets the proof use both the receipt and a certified law on each step.
The encoder's `countdown` theorem works with any fixed provider certified
for its progress law. Funding an entire pool and paying for the caller's
work are separate obligations.

Try a [provider that never moves the cursor](../examples/lib/stalled-encoder.vlib).

```sh
v=.lake/build/bin/v
"$v" check examples/lib/stalled-encoder.vlib --against examples/lib/segmented-delta.vlib
"$v" relink examples/segmented-delta.v examples/lib/segmented-delta.vlib examples/lib/stalled-encoder.vlib
```

The replacement lowers the published step bound for `advance` from
`s + 34` to `s + 1` and passes the ordinary contract check. The second
command deliberately fails at seven cells because the client gets its
original words back. [`Control.stuck`](../Proofs/EncoderControl.lean) proves
that any finite sequence of freshly funded calls succeeds and returns
the exact starting handle. A one-word input then suffices to disprove
the countdown law.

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
