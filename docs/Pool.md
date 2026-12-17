# Named programs

A program can borrow storage for a calculation, transfer responsibility for
an unfinished write, and specify the result it must deliver. From
the repository root, run this example after `lake build`.

```sh
v=.lake/build/bin/v
"$v" check examples/telemetry.v
"$v" trace examples/telemetry.v
"$v" relink examples/telemetry.v examples/lib/record.vlib examples/lib/record-compact.vlib
```

The [client](../examples/telemetry.v) keeps nonzero samples and records any
missed writes. Its header commits to the full drop history for every pool
with at least 13 cells. The first implementation takes 71 steps and two frames. The compact
provider inlines a private helper and takes 65 steps and one frame.

```v
use "lib/record.vlib";

pool steps 71 cells 13 frames 2 delivers ([4,0,8,15], [4,8,15], [4,0]) {
  array samples;
  push samples 4;
  push samples 0;
  push samples 8;
  push samples 15;
  array log;
  word misses = 0;
  for x in samples upto 4 {
    if x { call record(log, misses, x); }
  }
  drop samples;
  array report;
  if read first = log[0] { push report first; } else { push report 0; }
  push report misses;
  drop log;
  drop report;
  drop misses;
}
```

## Questions you can ask

Use `pool { ... }` to start without a declared budget. A header gives
`steps S cells C frames F`. It optionally adds `delivers ([...], ...)`
for the exact contents of **every array dropped, in order**, including
empty and temporary arrays. Use `delivers ()` for no array drops. Saved
words, private state at earlier points and array capacities are outside
this observation. To publish a saved word, append it to a report array.

| Command after `v` | Question |
|---|---|
| `check FILE` | What unconditional budget covers every branch? Does the declared header also hold? |
| `check FILE S C F` | Does the unconditional estimate fit these limits? |
| [`portable FILE [S C F]`](Modules.md#portable-admission) | Does the budget guarantee admission through conforming procedure changes? A bare pool yields an estimate. |
| [`next FILE TYPE N`](Resumption.md) | What do resume and cancel require for a handle of size N? |
| `price FILE NAME N` | What does this library definition cost at size N? |
| `run FILE S C F` | Does this one run pass every gate? |
| `trace FILE S C F` | Which reservations succeed, how far short are the refusals, and what is dropped? |
| `funding FILE C` | What is the exact minimum draw for this pool? |
| `explore FILE C` | Where do the price and results change, and what minimum draw and depth cover every size from C up? |
| `verify FILE S C F` | Do these steps and frames work for every pool with at least C cells? |
| `require FILE S F` | What is the least cell threshold guaranteeing admission at all larger sizes? |
| `compare LEFT RIGHT C` | Given enough steps and frames, do both programs drop identical arrays for every size from C up? |
| `check NEW --against OLD` | Does the replacement preserve signatures, public observations, ceilings, word formulas and procedure promises? |
| `relink CLIENT OLD NEW` | After that check, does the original client with this replacement still satisfy its header? |

`check` and `relink` enforce the header. Without explicit numbers, `run`,
`trace` and `verify` also enforce it. Give those commands explicit numbers
to investigate a failing header. `funding` uses the given cell count or
the declared one and computes the whole draw independently. `require`,
`explore` and `compare` answer their own queries even when the header
fails. `price` inspects library definitions independently of the pool. A leading `draw D;` inside a budgeted pool selects a smaller
step allowance. A zero-slot field and imports immediately inside the
opening brace are accepted for compatibility with earlier V pools.

For `verify` or `require`, append one comma-separated list to require
a prefix of the first array dropped. Use `--drops` followed by one list
per array to require the entire sequence. The argument `-` means an
empty array. With no observation, either command checks admission only.

```sh
"$v" explore examples/ingest.v 7
"$v" require examples/ingest.v 56 2
"$v" require examples/ingest.v 56 2 --drops 99 - 11,23,31
"$v" require examples/ingest.v 50 2
```

| Cells | Minimum draw | Delivered sample 31 | Pending IDs |
|---|---|---|---|
| 7–8 | 49 | No | 42 |
| 9–10 | 56 | Yes, on retry | None |
| 11 and up | 46 | Yes, first try | None |

The three thresholds are **7**, **9** and **11**. A test at eight
cells alone would miss the more expensive retry. The checker advances
by the smallest shortfall among refused reservations. A refusal-free
run covers the entire remaining range. If 4,096 jumps or the [work allowance](Prices.md#checker-limits) do not establish
the tail, the answer is inconclusive. A completed table can also show
that no amount of storage guarantees a particular goal.

[Profile.funding_iff](../V/Profile.lean) proves the exact minimum uniform
draw and frame count, including the case where storage is insufficient.
[Profile.least_storage](../V/Require.lean) proves both directions of the
threshold test. [Profile.same_outputs and changed_outputs](../V/Profile.lean)
cover comparisons and counterexamples. `compare` requires that each side
has enough cells throughout. It reports the two minimum budgets separately.
The [header theorem](../V/Claims.lean) includes completion, delivery, return
of all cells and frames, and the final step balance.

## Writing a pool or a procedure

After imports and an optional export list, declare linear types, then
functions and streams, then procedures and finally the pool. Each call
resolves to an earlier definition. A procedure owns its incoming arrays,
saved words and pending writes. Passing the same owner twice fails. A
raw `word` argument is a copy and disappears when the procedure returns.
Arguments can include expressions such as `len(a) + 3`.

```v
proc record(array dst, saved misses, word sample) {
  issue dst 1;
  match dst {
    left  { fill dst sample; }
    right { set misses = misses + 1; }
  }
}
```

Omit `returns` to return every owner in parameter order under the same
name. Otherwise write a list such as `returns (array data, saved total)`.
Pass word expressions directly in all call positions. The callee
signature identifies the word arguments. In `call f(a, word(7));` the
expression `word(7)` calls a helper named `word`.

A call such as `call f(a, 8) as (out, count);` names the results explicitly.
Without `as`, returned parameters keep their caller names. New results
take their declared names. A result cannot overwrite another live owner.

| Form | Effect |
|---|---|
| `array a;`, `word w = e;` | Allocate an empty array or a one-cell saved word. |
| `set w = e;` | Update a live word. Arithmetic wraps at 32 bits. |
| `push a e;`, `trim a;` | Append, or discard the last element if present. A push must be funded. |
| `if read x = a[i] { ... } else { ... }` | Bind a local word on a valid read. An invalid index takes the other arm. |
| `if pop x = a { ... } else { ... }` | Remove and bind the last word, or take the empty arm. Zero is a valid result. |
| [`resume(job, ...);`, `cancel(job);`](Resumption.md) | Consume a suspended handle using its declared method. The result can include a new handle. |
| `if fits resume job steps S cells C frames F { ... } else { ... }` | Compare the handle's next public price to three limits. Both arms keep the handle. Use `fits cancel` to test cancellation. |
| `if e { ... } else { ... }` | Test a nonzero word. Both arms must agree on live names and types. |
| `repeat N { ... }` | Execute N times and restore the owner types after each iteration. |
| `for x in a upto N { ... }` | Probe N positions. The body runs for each existing word in that prefix. It gets a copy of the word and cannot access the borrowed array. |
| `issue a e upto N;` | Turn a into `(pending \| array)`. A successful ticket or the original array must be handled. |
| `reserve a e upto N { ... } else { ... }` | Scope a ticket to the success arm. Both arms must restore the incoming context. |
| `fill a e;`, `cancel a;` | Write the reserved number of copies, or return the array with its spare capacity intact. |
| `pack a b as p;`, `unpack p as a b;` | Move two owners into or out of a pair. |
| `left a T;`, `right a T;` | Inject a into a choice with T as the type of the other arm. |
| `match a { left { ... } right { ... } }` | Select the active arm and bind its payload under the original name. |
| `drop a;` | Release an array or saved word. Every owner must be consumed by the end of the pool. |

`len(a)` counts initialized words. `a.spare` reads the unused capacity of
an array and `a.width` reads a pending ticket's obligation. A call saves
its destination's entry spare count across planning and writing. A
reservation with a literal width may omit `upto`. A computed width above
its limit takes the refusal branch before allocation, after expression
evaluation. A storage refusal pays the reservation charge and preserves
the entire input array. A failed mandatory gate prevents admission.

## Private representations

A library can write `linear Ticket = pending;` and publish `Ticket` in
its export list. The defining module alone can use `seal log as Ticket;`
and `open log;`. The representation may itself contain products or choices.
Sealing preserves physical storage, pending credits and potential. A
replacement must currently use the same named representation. The
[ticket library](../examples/lib/ticket.vlib) and [its client](../examples/ticket.v)
show how to transfer the obligation without exposing a fill operation.
[Prepare](../examples/prepare.v) uses a computed request, reads the granted
width inside the library, cancels the ticket and reuses the spare space.
Its contract proves that either exit preserves all initialized words.
On success it recovers at least the requested width and at least the old
spare capacity. The [booking provider](../examples/lib/booking.vlib)
publishes the width, initialized prefix, prefix length and pre-fill spare
on its sealed ticket.

To let clients reason about that space, declare
`linear Ticket = pending measure room = width;`. A procedure returning
`(Ticket | array) a` can promise `ensures a.left.room >= n` on success.
Use `==` for an exact amount or `<=` for a ceiling. Add `ensures a.left`
to require success on every call. Use `ensures a.right.contents == a.contents`
to require the original words in order on refusal. See
[procedure postconditions](Postconditions.md) for a checked retry that
uses spare capacity after cancellation.

## Procedure ceilings

Use `interface` on a library to inspect its public contracts. See the
[portable pricing worksheet](Portable.md) for a worked example. Inference
uses the public ceiling at every nested procedure call. A procedure
may also publish a checked ceiling after its signature, as in
[record.vlib](../examples/lib/record.vlib).

```v
budget steps s + 10 cells 2*s + 3 frames 2 growth 1
```

Here `s` bounds the total logical input length, counting reserved slots
immediately. The variable `n` in a step polynomial is `s + growth`.
The price includes dispatch. The initial `s` covers potential and the
`2*s` cell term allows for overlapping allocations. The numbers bound
extra demand above entry. Growth bounds the increase in logical size.
Use a polynomial in `n` and `bits(n)` after `steps s +`. The other three
ceilings are nonnegative integers. `price` prints the published ceiling
and, for small enough bodies, a second estimate for the linked code. See
[Procedure.billed and replaces_sound](../V/Provider.lean).

The named frontend accepts 128 live fields, 64 fields per signature list,
32 nested block levels and 512 commands per block. A counted loop, visit
or reservation may specify at most 4,096 iterations or slots. The compiler
limits local operations and directly requested slots to 16,384 each per
pool or procedure, expanding counted visits. A procedure call reuses its
checked summary. Its arguments count locally. Its full growth and price
are included in the caller's bounds. Both arms are checked, even inside a
zero-iteration loop.
See [modules](Modules.md), [word helpers](Scalar.md), [array loans](Loan.md)
and [streams](Stream.md) for their individual rules and limits.
