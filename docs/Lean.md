# V libraries in Lean

The V file contains the executable algorithm, resource bill and automatic
guarantees. A companion Lean file can state a stronger law, prove it for
an export and let clients use it through a contract. The shipped examples
leave the V grammar and the original library files unchanged.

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
| [Encoder](Resumption.md#counting-funded-resumes) | An exact count of funded resumes to internal completion. The current buffer keeps its length and capacity. | A fresh quote per turn, with arbitrary reset words. The encoded contents need a separate proof. |
| [Duet and primed](#compose-procedure-laws) | A paired yield preserves both prefixes. Completion restores any unmatched word. A caller that pushes two words gets those exact words back. | The selected reader operations must satisfy their extra laws under the same observation. |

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
open V V.Named V.Store

def source := include_str "../lib/insert.vlib"
def insert := vproc "insort_right" from source

#check insert.api
#check insert.provider
#check insert.casesOf
#check insert.output
#v_cases insert
```

Paths in `include_str` are relative to the Lean file. The example assumes
a file one directory below the root. Add each source dependency to the
proof target in [lakefile.toml](../lakefile.toml) so changes invalidate
the proof. For multiple files, supply a [source graph](#compose-procedure-laws).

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
3. **Inspect the cases.** `#v_cases f` prints a checked equation for
   `f.casesOf` with the parameter names from V. Follow each decision to
   `post` to see the output passed to the law. This is a provider's view.
   It can show the representation of a sealed owner and private helpers.
   The public interface still comes from `f.api`.
4. **Prove the law.** Apply `f.certify`, introduce the input tuple and
   allowance, then run `v_cases` to use the same equation in the goal.
   [`Buffer.reserve_cases`](../V/Cases.lean) supplies the relevant space
   inequality in each branch. [`Loan.Each.run`](../V/Loan/Each.lean)
   handles a full mutable scan once a per-visit invariant is established.
   [`Stream.Merge.run`](../V/Stream/Merge.lean) handles a two-reader scan
   emitting the selected head once the preference expression is proved.
   `f.satisfies_of_eq` applies a certified law to a particular result.

## Try a proof

Run `lake env lean examples/ProofCases.lean` to inspect the
[worked proofs](../examples/ProofCases.lean). For
[`record`](../examples/lib/record.vlib) the two calls to `post` show
exactly where the counter changes. The proof starts with

```lean
theorem recorded : record.api.certifies records record.provider := by
  apply record.certify
  rintro ⟨(b : Buffer), (m : Saved), (v : Word), _⟩ s
  v_cases
  apply b.reserve_cases 1 s
```

The first goal has a pending ticket and evidence of enough space. The
second has the original buffer and a strict bound on free space. The
remaining proof uses `Buffer.ready_spec` and ordinary Lean simplification.
The booking example shows a width check before reservation and reading a
ticket's width before cancelling it.

For the [encoder](../examples/lib/segmented-delta.vlib), read the active
payload of `#v_cases advance` as `(buffer, position, previous)`. Its three
projections are `a.fst`, `a.snd.fst` and `a.snd.snd`. A single local
`result` binds the return word and edited buffer of `encodeOne`. Both
guards use the original length because every in-place loan preserves it.
The [proof](../Proofs/Encoder.lean) uses this equation to show how the
count of remaining turns changes. `finish` recovers the current buffer
from either an active or completed handle.

The [reducer](../V/Proof/Reduce.lean) proposes an equation by evaluating
the existing transformer on symbolic inputs. Lean's kernel checks the
equation before display or use. The [normalization rules](../V/Proof/Normalize.lean)
move a continuation through a match, expose word comparisons, and use
the branch hypothesis to remove redundant tests. Repeated results can
share a local name in the equation. This leaves the V bill unchanged.
The command and tactic cover closed procedure exports and a subset of
operations.
For example, a mutable loan can stay as a call to a named helper whose
algorithm still needs its own proof. For an unsupported operation, state
a closed equation for `f.casesOf` and use `kernel_rfl` if it holds by
definitional equality. [The command tests](../tests/Proof.lean) show the
quantified form. Stream proofs use `StreamExport` separately.

## Compose procedure laws

The [Drain](../Proofs/Drain.lean), [Duet](../Proofs/Duet.lean) and
[primed](../Proofs/Primed.lean) proofs follow the imports in the three
V files from the [paired reader experiment](Resumption.md#pair-two-readers).
There are two questions at each procedure boundary. What does this body
do with its dependencies linked? Which implementation does the next
caller actually select? The answer to the first question supplies a law
for that caller if the linker keeps the body in place. A replacement
needs evidence of its own. In particular, `Primed.fromDrain` requires the
linker to keep Duet's start and step procedures.

The embedding lists each source once in dependency order, with the root
last. A file in `Proofs/` can inspect the step procedure directly.

```lean
import Proofs.Drain
open V V.Library

def source : Named.Source :=
  ⟨"duet.vlib", [("drain.vlib", Drain.source),
    ("duet.vlib", include_str "../examples/lib/duet.vlib")]⟩

def stepPair := vproc "stepPair" from source

set_option maxHeartbeats 4000000 in
#v_cases stepPair using [Drain.takeLast, Drain.stop]
```

A quoted `use` path must match a logical name exactly. The embedding
does no filesystem resolution or normalization. The kernel checks the
listed texts with the ordinary module elaborator, including scope, type
identity and protocol checks. The source fixes the caller, nominal
layout, public contracts and original bindings. You can vary the linked
implementations under those signatures without changing the client proof.

With `using`, the equation stops at direct procedure calls. In the proof
apply `f.certifyLinked`, introduce the inputs and balance, then run
`v_cases using [Drain.takeLast, Drain.stop]`. The tactic exposes a
`g.call` obligation. Choose a law, apply `g.useLaw` with evidence for that
law and prove the continuation for every answer it permits. The names
suggest which objects to use. Lean checks the entire equation, including
the selected implementations. Omitting a required export is an error.
To follow the original bindings into their bodies, start with `f.certify`
and use plain `v_cases`.

The reader laws take an observation `read` from a handle to its remaining
words. On a yield, the old sequence equals the successor's sequence
followed by the yielded word. On completion it is empty. Cancellation
recovers the remaining sequence. The paired reader uses these laws for
**any** `read` and provider environment satisfying them. In particular it
never needs the implementation of the reader's pop. The final
certificates instantiate `read` with the original buffer data.

For example, suppose the first reader yields `x` and successor `u` but
the second finishes. The first yield gives `read a = read u ++ [x.value]`.
The cancellation law gives `left.data = read u`. The author combines these
equalities with `Duet.pushed` to prove that pushing `x` onto `left` restores
the entire original input. Returning zero instead would preserve every
length and fail this proof.

| Proof step | Meaning |
| --- | --- |
| `f.assumes env law` | The implementation actually selected for a call to `f` satisfies the extra law. |
| `f.certifyLinked` | Prove the body of `f` with its own direct calls linked in `env`. |
| `g.useLaw` | Continue after a call to `g` for every output its law permits, any usage and any free-cell balance. |
| `f.assumes_of_linked` | Reuse the linked proof one level higher when `env` leaves `f` in place. |
| `f.assumes_of_replacement` | Supply a proof for the actual replacement when `env` replaces `f`. |
| `f.certifyOriginal` | Recover the ordinary source certificate with the original bindings. |

For a law conditional on entry space, `certifyAt` uses `body.check Eq`
and `useLawAt` applies the law at the precise balance of a `callAt`.
This form currently needs an explicit case equation.
The [forwarding test](../tests/Proof.lean) passes a one-cell reservation's
success condition through a call. Neither rule infers the exact usage of
a provider from its data law.

`Primed.linked` uses just the two Duet laws. `Primed.fromDrain` discharges
both from the Drain laws under the selection conditions above. The result
contains the exact two words the caller pushed and a successor observing
both original sequences. The automatic V guarantee fixes the exit and
remaining lengths.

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
