# V libraries in Lean

The V file contains the executable algorithm, resource bill and automatic
guarantees. A companion Lean file can state a stronger law, prove it for
an export and let clients use it through a contract. The shipped examples
leave the V grammar and all three library files unchanged.

## Read the claims

From the repository root, build the proofs and run the
[inspection file](../examples/LibraryLaws.lean).

```sh
lake build Proofs
lake env lean examples/LibraryLaws.lean
```

The report puts V's interface listing beside Lean definitions, theorem
types and axiom dependencies. It uses the sources embedded at build time.
Rebuild after editing a library. The listing is curated. Other declarations
in those libraries have no implied data guarantee.

| Export | Additional result | Premise or scope |
| --- | --- | --- |
| [stackPush and stackPop](../Proofs/Stack.lean) | A successful push followed by pop returns the pushed word and restores the original sequence. Empty pop keeps the saved word. | The laws observe `Stack.items`. The composition allows separate free space at each call. It makes no claim about restoring capacity. |
| [insort_right](Refinement.md) | Exact insertion, multiplicities, and the free space needed for success. Refusal returns the entire original buffer. | Ordering needs sorted input. Multiplicities hold on any successful call. |
| [mergeSorted](../Proofs/Merge.lean) | The output equals Lean's `List.merge` and preserves all multiplicities. | One pass, for arbitrary readers. Two ascending readers give ascending output. The theorem does not cover reserving or extending a destination. |

**Replacement needs separate evidence.** A V `--against` check preserves
the published V guarantees. A client that assumes a Lean law also needs
a proof for the first V-compatible provider the resolver selects.
[Append-only insertion](../Proofs/InsertControl.lean) passes the first
check and violates the law. The [client proof](../Proofs/InsertClient.lean)
works with any table certified for that law. Stack and merge have
proofs for the current exports. Ordinary stream replacement checks
argument and result shape, work and output bounds.

## Write a proof

Import [`V.Proof`](../V/Proof.lean) for the Lean authoring tools. Here
is the beginning of the [insertion proof](../Proofs/InsertProof.lean).

```lean
import V.Proof
open V V.Named

def source := include_str "../lib/insert.vlib"
def insert := vproc "insort_right" from source

#check insert.api
#check insert.provider
#check insert.casesOf
#check insert.output
```

Paths in `include_str` are relative to the Lean file. The example assumes
a file one directory below the root. Add each source dependency to the
proof target in [lakefile.toml](../lakefile.toml) so changes invalidate
the proof. The embedding currently handles self-contained libraries.

1. **Choose an interface.** `vproc` infers the fields of the current
   export. Lean checks the proposed layout against the actual V procedure.
   Its bill and clauses come from the current file. To require a particular
   nominal interface, give the `Export` type explicitly as in
   [stack](../Proofs/Stack.lean). `PublicSequence` checks the public
   observation's name, path and contents. `items.owner` fixes the nominal
   kind of the input and both branches of the result. Distinct sealed
   owners can have identical Lean representations. To preserve an earlier
   price or contract, also compare against that independent interface.
2. **Write the law.** A `Signature.Law` receives the inputs, free cells at
   entry and outputs. Lay out each tuple in declaration order with a final
   `Unit`. Named patterns such as `fun (xs, value, _) free (out, _) => ...`
   make the connections visible. Keep the mathematical predicate separate
   so it can be reused for other implementations. In proofs, annotate
   binders such as `(v : Word)` when type-class inference sees only the
   encoded field kind.
3. **State the cases.** Give the equation for `f.casesOf` in terms of
   observable decisions and a continuation `Q` applied to each result.
   `kernel_rfl` submits reflexivity for the closed equation. The kernel
   checks it against the actual bound program. The equation is a proposal
   by the author. A mismatch can still be hard to diagnose because Lean
   may print the unreduced left side.
4. **Prove the law.** Apply `f.certify` and rewrite with the equation.
   [`Buffer.reserve_cases`](../V/Cases.lean) supplies the relevant space
   inequality in each branch. [`Loan.Each.run`](../V/Loan/Each.lean)
   handles a full mutable scan once a per-visit invariant is established.
   [`Stream.Merge.run`](../V/Stream/Merge.lean) handles a two-reader scan
   emitting the selected head once the preference expression is proved.
   `f.satisfies_of_eq` applies a certified law to a particular result.

## Why the distinction matters

[Two interface regressions](../Proofs/Interfaces.lean) arose during review.
Changing `Stack` to a different owner with the same representation can
leave a theorem on lists true. Adding an unused word argument to a stream
can leave its list-based evaluator unchanged. Both altered programs are
valid V. The tests prove that the required typed exports cannot be built
from them. A stream proof uses vectors whose lengths come from its checked
signature.

[`Prog.transform`](../V/Contract.lean) shares sequencing, iteration,
branching and balance propagation between abstract imports and concrete
case proofs. [`Store.casesOf`](../V/Cases.lean) specializes the primitive
rule to expose actual choices. The soundness theorem connects it to
`Prog.run`. [`Signature.certifies_iff`](../V/Refinement.lean) reuses the
ordinary price, ownership and postcondition evidence. None of these
proofs run when a V program executes.

The kernel needs to reduce closed V source. [`stableSort`](../V/Sort.lean)
uses explicit length bounds during reduction of the fact checker. Its
proof of equality with Lean's standard merge sort allows the compiled
checker to keep the optimized implementation. See the
[verification boundary](Verification.md) for assumptions about source
and loading.

See also the [experiment and mutation replay](../experiments/library-laws/README.md).
