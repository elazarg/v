# Proving a library's data law

The [insertion library](../lib/insert.vlib) promises to return the
original words on refusal. On success, its V clauses constrain length
and spare capacity. A caller that intends to search the result also
needs to know where the new word went.

## What the caller gets

[`V.Library.Insert.certified`](../Proofs/InsertProof.lean) proves a stronger
contract for the exported `insort_right` procedure. It covers every buffer
`b`, unsigned 32-bit word `v` and number of free cells `s` at entry.

| Condition | Guaranteed result |
| --- | --- |
| `s < b.required 1` | Refusal returns the entire original buffer, including capacity. |
| `b.required 1 ≤ s` | Success returns a permutation of `v :: b.data`, including multiplicities. |
| Enough space and ascending input | The output is ascending and equals `insertRight v b.data`. |

[`insertRight`](../V/Library/Insert.lean) inserts before the first strictly
greater word, or at the end. The proof covers empty arrays, repeated
values and the maximum word used as a sentinel. It assumes no particular
length limit. Equal words have no observable identity.

The [storage threshold](../V/Buffer.lean) is zero if a slot is spare.
Otherwise it is `max(length + 1, 2 * capacity)` free cells, since the
old allocation stays live during growth. This part of the stronger
contract commits a provider to the same success boundary. A full
two-word buffer needs four free cells. The [example pool](../examples/insert.v)
needs seven **total** cells to meet its delivery promise, including the
rest of its live state.

## Check the difference

Run from the repository root. The default build includes the Lean proofs.
Use `lake build Proofs` to check just the proofs and their dependencies.

```sh
lake build
v=.lake/build/bin/v
"$v" check examples/lib/append-only.vlib --against lib/insert.vlib
"$v" relink examples/insert.v lib/insert.vlib examples/lib/append-only.vlib
```

The first V command succeeds. The [replacement](../examples/lib/append-only.vlib)
meets the price and all declared V clauses. The last command deliberately
fails at seven cells. Inserting 4 into `[1,6]` produces `[1,6,4]` where
the client expected `[1,4,6]`. [`Control.rejected`](../Proofs/InsertControl.lean)
uses the same counterexample to disprove the universal law for that provider.

## How the proof connects to source

1. [`Named.embedded`](../V/Refinement.lean) lexes a self-contained library
   and uses V's module elaborator to find an exported procedure.
   [Lake](../lakefile.toml) tracks the V files used by `include_str`.
   The ordinary signature check still has to pass.
2. [`v_cases`](../V/Proof.lean) exposes both continuations of the bound
   program using the [case rules](../V/Cases.lean). Lean checks the
   generated equation against the code, including the call to `place`.
   [`CodeProof.resolved_eq`](../Proofs/InsertProof.lean) identifies this
   private helper with the algorithm used in the loop proof by submitting
   reflexivity to Lean's kernel. See [V libraries in Lean](Lean.md).
3. [`Loan.Each.run`](../V/Loan/Each.lean) turns a proof about a single
   visit into a result for a full forward mutable scan. The invariant
   relates registers to an accumulator. For insertion, the accumulator
   is the carried word. Each visit writes the lesser word and keeps the
   greater one. A final maximum word lets the last carry be written.
4. [`Signature.certifies_iff`](../V/Refinement.lean) reuses the price,
   ownership accounting and exit guarantees. The remaining obligation
   is the relation on input, free space and output for every execution.

## Using a different implementation

The [Lean client](../Proofs/InsertClient.lean) proves `Client.verified`
with only the strengthened contract available at its call site. It
brings sorted input and enough space, discards the exit tag and gets
the exact sorted result within the published budget.

`Client.link` applies [`Import.substituteWith`](../V/Refinement.lean) to
any provider table certified for those laws. Each proof must cover the
first procedure selected by the ordinary resolver. `Control.rejected_first`
shows why adding the correct library later in the table cannot rescue
the append-only binding.

These additional laws live in Lean. The CLI checks declared V clauses
and can replay a named pool with `relink`. The proof assumes the source
text included by Lean and uses V elaboration as its meaning. See the
[verification boundary](Verification.md).
