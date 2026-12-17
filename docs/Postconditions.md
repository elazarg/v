# Procedure postconditions

A procedure can promise **which exit it takes** and **how its owners
change**. The checker proves each `ensures` clause for all typed
arguments and every free-cell allowance, including zero. These proofs
are separate from the [budget for running the call](Pool.md#procedure-ceilings).

Try the [batch library](../examples/batch/README.md) from the repository root.

```sh
v=.lake/build/bin/v
"$v" check examples/batch/offsets-first.vlib
"$v" check examples/batch/recover.vlib
```

## Publishing an amount

The [ticket library](../examples/batch/ticket.vlib) names the width of a
pending write. Its `release` procedure takes a sealed ticket and returns
an array under the same name.

```v
linear Ticket = pending measure room = width;

proc release(Ticket t) returns (array t)
    ensures t.spare >= t.room {
  open t;
  cancel t;
}
```

The left side reads the **result**. The right side reads the **original
argument**, even though the procedure consumed it. A caller can rely on
at least the original ticket width in unused cells after cancellation.

A [batch](../examples/batch/batch.vlib) can publish both ticket amounts.

```v
linear Batch = (Ticket, Ticket)
  measure records = first.room
  measure offsets = second.room;
```

Use `first` and `second` to navigate pairs. Each storage owner exposes
the following natural numbers in contracts.

| Owner | `length` | `spare` | `width` |
| --- | --- | --- | --- |
| `array` | Initialized words | Capacity minus length | Unavailable |
| `pending` | Initialized prefix | Capacity minus prefix length, including the reservation | Slots to fill or cancel |

At a sealed type, use only its published names. A client can write `job.offsets`. The private path
`job.second.room` is inaccessible. Named measures are available in
contracts only. They add no word expressions or storage. A sealed type
can publish a measure named `length` explicitly. Choose a unique
name per type. The selectors `first`, `second`, `left`, `right`, `spare`,
`width` and the keywords `measure`, `ensures` are reserved.

## Preserving initialized words

An array exposes its initialized words as `contents`. A pending reservation
exposes the same sequence, excluding the unfilled suffix. Compare a result
sequence with an input sequence using `==`. For example, the
[insertion library](../lib/insert.vlib) includes these two promises.

```v
ensures xs.left when xs.spare >= 1
ensures xs.right.contents == xs.contents
```

The first clause requires success when the array has space. The second
requires the original words in the original order whenever the procedure
returns the right arm. It puts no condition on the left arm. A provider
that increments each word on refusal can preserve length and spare space,
but fails the second clause.

Sequence equality implies equal lengths. It leaves capacity open. For
example, a reservation can grow an array before the caller cancels it.
To preserve the spare space too, add `ensures xs.right.spare == xs.spare`.

Use `sequence` to expose a named sequence through a sealed owner.
The [ticket](../examples/batch/ticket.vlib) and
[batch](../examples/batch/batch.vlib) use this pattern.

```v
linear Ticket = pending measure room = width sequence prefix = contents;

proc release(Ticket t) returns (array t)
    ensures t.contents == t.prefix
    ensures t.spare >= t.room {
  open t;
  cancel t;
}
```

A wrapper can forward this observation with `sequence entries = first.prefix`.
Only the defining module can select that private field. A caller can
refer to `entries` in contracts. Sequence names share a namespace with
numeric measures. They support equality only, with no arithmetic,
literal values, guards or runtime reads. A call uses the equality only
if the provider publishes it.

## Promising an exit

Place any clauses after the signature and optional `budget`, before
the opening brace. Omit separators between clauses. Every clause must
hold. For example, consider a result `(Ticket | array) a` where the
right arm means refusal.

| Clause | What a caller can conclude |
| --- | --- |
| `ensures a.left.room >= n` | If the result takes the left arm, its ticket covers at least the input word `n`. A refusal still satisfies this clause. |
| `ensures a.left` | The result always takes the left arm. A provider that always refuses fails this check. |
| `ensures a.left when a.spare >= 2` | The left arm is required whenever the input array has at least two spare slots. Either exit is allowed below the threshold. |
| `ensures a.right.spare == a.spare` | On refusal, the returned array has exactly as much spare room as the input. |
| `ensures a.left.room <= 8` | On success, the ticket requires at most eight slots. |

A path ending in `left` or `right` requires **all** its selected tags.
An optional `when` compares an input owner measure to an unsigned
32-bit literal with `>=` or `<=`. A caller can use the promise whenever
it can establish the guard. For example, `ensures s.right when s.depth <= 0`
promises that an empty stack takes the right exit. Every call must meet
the resource ceiling, even if a guard is false.

A path ending in a measure constrains the amount **only when all
selected tags occur**. With no tags, the bound holds unconditionally.
Sum selectors are allowed only on results. Use `>=` for a lower bound,
`<=` for an upper bound or `==` for both. The checker expands a numeric equality
into its two inequalities and prints them separately.

The right side can be an unsigned 32-bit literal, a by-value `word`
parameter or an input measure. A word or measure can have one offset
`+ k` or `- k` with an unsigned 32-bit literal `k`. Calculations use
natural numbers. Subtraction stops at zero and addition can exceed
4294967295 without wrapping. The language of bounds excludes `saved`
values, word computations and array contents.

## Reusing a slot

The [stack](../lib/stack.vlib) exposes `depth`, `room` and the sequence `items`. The
[exchange procedure](../examples/lib/stack-replace.vlib) calls
`stackPop`, then `stackPush` only on the successful exit.

| After the call | Guaranteed by the interface |
| --- | --- |
| Pop from a nonempty stack | Left exit, depth `d - 1`, room `r + 1` |
| Push to that successor | Left exit, depth `(d - 1) + 1`, room at least `(r + 1) - 1` |
| Pop from an empty stack | Right exit, both measures and all items unchanged |

The first success guarantees room for the second call even when the
pool has zero free cells. The exchange publishes both exit guards,
exact depth and a lower bound on room after success. At zero depth
the pop must take the right exit. At positive depth the successful
exchange returns to exactly the entry depth. Its client separately
checks the old and new top words.

```sh
"$v" check lib/stack.vlib
"$v" check examples/lib/stack-replace.vlib
"$v" check examples/stack.v
```

The [drain](Resumption.md#prove-two-yields) uses the same rules to
promise completion at zero and a successor with one fewer word on
every yield.

## Proving a retry

The [recovery library](../examples/batch/recover.vlib) first proves a
contract for an arbitrary batch. Its private tickets can be any width.

```v
proc reopen(Batch job) returns (array records, (pending | array) index)
    ensures index.left when job.offsets >= 2
    ensures records.contents == job.entries
    ensures index.left.contents == job.positions
    ensures index.right.contents == job.positions
    ensures index.left.width >= 2 {
  call abandon(job) as (records, index);
  issue index 2;
}
```

The `abandon` contract promises `offsets.spare >= job.offsets`.
When the guard holds, the returned index has room for `issue index 2;`
even if no free cells remain. Asking for three slots breaks the proof.

The second procedure tries to book a batch and reopens the index on
success. It returns a nested choice and the records array.

```v
proc recover(array records, array index)
    returns (((pending | array) | array) index, array records)
    ensures index.left
    ensures records.contents == records.contents
    ensures index.left.left.contents == index.contents
    ensures index.left.right.contents == index.contents
    ensures index.left.left.width >= 2 {
```

| Returned path | Meaning in this implementation |
| --- | --- |
| `index.left.left` | Booking succeeded. The caller gets a fresh reservation for two offsets. |
| `index.left.right` | Booking failed. The caller gets the index array back. |
| `index.right` | A retry after a complete booking failed. The first clause rules this out. |

Both reachable paths preserve the original records and index words.
Booking and cancelling may still change the two capacities. On success,
`book` promises `job.left.offsets >= 2`. That discharges
the guard on `reopen`. The checker can eliminate its refusal arm using
only the published contract. Removing either promise breaks the proof.
The original booking can still fail. Use a [pool delivery claim](Pool.md#questions-you-can-ask)
to require specific data across pool sizes.

## What the checker tracks

A call contributes its result types and declared clauses, even within
the same file. The checker substitutes the caller's bounds into each
promise. Multiple lower bounds on a result combine by pointwise maximum.
An upper bound must follow from a known ceiling. A ticket covering at
least three writes might require more. To prove that a fill leaves at
least the old spare minus three, the caller needs an **upper** bound of
three on the width.

The checker discards an exit when a single observation on that exit
would need to be both above and below incompatible bounds. After
substitution, it checks whether a retained upper bound plus one is at
most the combined lower bound for **every** input. For example,
[primed](../examples/lib/primed.vlib) pushes one word onto each of two
arrays before calling a [paired reader](Resumption.md#pair-two-readers).
The first completion arm returns a first array with length at least one
and at most zero. The second arm makes the same impossible promise about
the second array. Only a yield remains. Equal or crossing bounds leave
the exit possible. The test is sufficient and can miss contradictions
between different observations.

The analysis follows tags through `match`, tracks both outcomes of an
unknown word test and refines the length on each arm of `if pop`.
A fixed-length loan preserves length and spare. A counted `repeat`
passes the possible outcomes of one iteration to the next. For example,
`push a 1; trim a;` preserves length and leaves at least the original
spare. A lone `trim` on a possibly empty array cannot promise a new slot.

A bound can mention only one input per clause. The checker can retain
separate bounds from several inputs, but cannot express the sum of
two unknown lengths. It can also lose information after converting an
owner size to a word, or when a proof needs a relationship between an
exit tag and an earlier input that has already gone out of scope.

The checker tracks the input path from which the words came. It follows
that path through moves, reads, reservation, cancellation and published
equalities. A write, trim, fill or mutable loan forgets the origin.
Consequently a program can restore every word and still fail to prove
preservation. General transformations need a separate proof, as in
[sorted insertion](Refinement.md), or a concrete delivery check.
These observations cost no V steps
or cells, and the checker never compares runtime arrays to infer a clause.

Each type can declare up to 64 measures and sequences in total. Each
procedure can declare up to 64 clauses after expanding numeric equalities.
A sequence equality counts once. A projection
can contain up to 64 selectors. The analysis keeps at most 128 alternatives
and 128 upper bounds per observation. When a product has too many
alternatives it keeps facts shared by the alternatives on each side.
It removes redundant upper bounds before and after call substitution,
then keeps a deterministic selection of independent bounds at the limit.
It starts with 131,072 units per input
alternative and distinct guard. Clauses with the same guard share an
analysis. Loops divide the allowance among visits and live alternatives.
If a natural subtraction prevents an upper proof, the checker can try
one threshold where a retained bound starts to suffice. It checks both
sides of the threshold independently, with no recursive splitting.
This can add two analyses per clause and input alternative.
Exceeding a limit during analysis discards information. An unknown arm
remains possible. A `cannot prove ensures` error reports the first
unresolved observation, such as another possible exit or a missing
upper bound. It also flags input alternatives merged at the shape limit.
The clause may still hold at runtime. For example, a caller can lack a
bound simply because the callee did not publish it.

[Clause.Holds](../V/Post/Path.lean) defines the meanings of the clauses.
[Fact.check_sound](../V/Post/Split.lean) and
[Procedure.obeys_declared](../V/Pool.lean) connect accepted clauses to
execution. [Fact.publish_sound](../V/Post.lean) justifies what a caller
can use. See the [request proof](../V/Request.lean) and
[replacement rules](Modules.md#checking-replacement).
