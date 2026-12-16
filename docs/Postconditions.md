# Procedure postconditions

A procedure can promise **which exit it takes** and **how much room
it returns**. The checker proves each `ensures` clause for all typed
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

Use `first` and `second` to navigate pairs, `spare` for unused array
capacity and `width` for pending slots. At a sealed type, use only its
published names. A client can write `job.offsets`. The private path
`job.second.room` is inaccessible. Named measures are available in
contracts only. They add no word expressions or storage. Choose a unique
name per type. The selectors `first`, `second`, `left`, `right`, `spare`,
`width` and the keywords `measure`, `ensures` are reserved.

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
| `ensures a.right.spare >= a.spare` | On refusal, the returned array has at least as much spare room as the original input array. |

A path ending in `left` or `right` requires **all** its selected tags.
An optional `when` on a tag compares one input owner measure with an
unsigned 32-bit literal. It describes space already owned on entry.
A caller can use the guarantee if it knows at least that amount.
There is no obligation on the caller to supply it. A call with less
room still has to meet the other clauses and the resource ceiling.

A path ending in a measure requires the lower bound **only when all
selected tags occur**. With no tags, the bound holds unconditionally.
Sum selectors are allowed only on results. A lower bound can be an
unsigned 32-bit literal, a by-value `word` parameter or an input measure.
Amounts compare as natural numbers. The syntax excludes arithmetic,
`saved` values and array contents.

## Proving a retry

The [recovery library](../examples/batch/recover.vlib) first proves a
contract for an arbitrary batch. Its private tickets can be any width.

```v
proc reopen(Batch job) returns (array records, (pending | array) index)
    ensures index.left when job.offsets >= 2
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
    ensures index.left.left.width >= 2 {
```

| Returned path | Meaning in this implementation |
| --- | --- |
| `index.left.left` | Booking succeeded. The caller gets a fresh reservation for two offsets. |
| `index.left.right` | Booking failed. The caller gets the index array back. |
| `index.right` | A retry after a complete booking failed. The first clause rules this out. |

On success, `book` promises `job.left.offsets >= 2`. That discharges
the guard on `reopen`. The checker can eliminate its refusal arm using
only the published contract. Removing either promise breaks the proof.
The original booking can still fail. Use a [pool delivery claim](Pool.md#questions-you-can-ask)
to require specific data across pool sizes.

## What the checker tracks

For this proof, a call contributes its result types and declared clauses,
even within the same file. Publish each fact the next caller needs.
The analysis tracks possible tags and a lower bound per amount. It can
compare literals and recognize the same input reference. It may lose
precision when two bounds on a result are incomparable.

The checker follows known variants through `match`. It considers both
arms of a word test, forgets facts across a positive `repeat`, and can
lose track of arithmetic or size reads converted to 32-bit words.
It can exclude a reservation refusal when both the request limit and
the known spare capacity cover the request.

Each type can declare up to 64 measures. Each procedure can declare
up to 64 clauses. A projection can contain up to 64 selectors. The
analysis caps alternatives at 128 and starts with an allowance of
131,072 units per input alternative and distinct guard. Clauses with
the same guard share an analysis. Exceeding a limit during analysis
replaces information with an unknown. An unknown arm remains possible.
An error saying `cannot prove ensures` can mean insufficient information.

[Clause.Holds](../V/Post/Path.lean) defines the meanings of the clauses.
[Fact.check_sound](../V/Post/Shape.lean) and
[Procedure.obeys_declared](../V/Pool.lean) connect accepted clauses to
execution. [Fact.publish_sound](../V/Post.lean) justifies what a caller
can use. See the [request proof](../V/Request.lean) and
[replacement rules](Modules.md#checking-replacement).
