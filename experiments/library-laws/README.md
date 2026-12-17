# Does a V library make a useful Lean object?

**Recommendation** — Keep executable V and its ordinary contract readable
on their own. Offer an optional Lean interface for data laws and a way to
inspect the two together. Defer a source-level `refines` declaration until
it can identify a particular law and make the relevant proof mandatory
when selecting a replacement.

## What changed

At `dcc5716`, the insertion proof rebuilt a typed program with explicit
products, sum distribution, dispatch and cleanup. At `65ddf18`, it
stated what happens on the two results of a reservation. The kernel
checked that equation against a specialization of the same precondition
transformer used for client proofs. The file went from 130 to 71 lines.
The [current proof](../../Proofs/InsertProof.lean) uses `v_cases` to
derive this equation and takes 59 lines.
The separate [137-line algorithm and loop proof](../../V/Library/Insert.lean)
did not change. The shared logic and tooling grew. The line count measures only
boilerplate in one provider proof.

We also applied the method to a sealed stack and tried a reusable
two-reader traversal lemma on a merge stream. The [guide](../../docs/Lean.md)
lists the guarantees and their scope.

## Review

Three independent agents reviewed the work without the implementation
conversation. They could inspect the examples. These were exploratory
reviews, with no held-out task or independent human evaluation.

- A proof author followed the examples and proved the missing push law
  in 34 lines, reusing the pop proof's public observation. That proof
  became the basis of the checked push and pop composition. The author
  needed to infer the case equation from existing proofs and storage
  operations. This prompted the experiment below.
- An implementer changed the nominal owner while preserving its Lean
  representation, then added an unused word argument to merge. The
  initial proofs still passed. The revised stack interface fixes the
  input and both result tags. The stream interface fixes arities and
  uses vectors at the call. [Negative proofs](../../Proofs/Interfaces.lean)
  establish that the altered libraries cannot supply the required objects.
- A library reader found the initial replacement guarantee unclear.
  The revised [report](../../examples/LibraryLaws.lean) prints the client
  assumptions and the counterexample to ordinary substitution. The
  reader reviewed it again and found that distinction clear.

## Deriving the cases

[`#v_cases` and `v_cases`](../../V/Proof.lean) use the same kernel-checked
equation for inspection and proof. Stack push and pop and sorted insertion
now use this path. When push writes zero, the generated equation changes
with the code and the proof fails at the application of the law. The
goal shows `write p fun index => 0#32`. The
[record and booking examples](../../examples/ProofCases.lean) exercise
a private call, arithmetic on refusal, a caller-supplied width and
cancellation.

A further reviewer tried the tools on `takeLast` from
[`drain.vlib`](../../examples/lib/drain.vlib). They proved that a
successful call returns the last word and preserves the prefix and
capacity. They then encountered an unsupported `match` in the segmented
encoder's `finish`. The reducer now handles a sum-valued input by moving
the continuation through the match. The reviewer's proof of recovery
works with `v_cases` and a case split on the input. This remains an
exploratory exercise with the guide and other proofs available.

## From a turn to completion

At `957a749`, the equation for `advance` printed the same `encodeOne`
application four times. It also repeated the first guard on the path
where that guard had failed. The [normalizer](../../V/Proof/Normalize.lean)
now exposes two word comparisons and binds a single helper result inside
the guarded branch. This is a change in how Lean presents the logical
result. The executable still runs the original checks.

The [countdown proof](../../Proofs/Encoder.lean) uses ordinary Lean
arithmetic on that equation. A fresh reviewer checked the scope of the
claim and tried a generalization to any certified resume provider.
The final `completion` theorem includes that generalization. Each turn
gets a fresh quote. See [counting funded resumes](../../docs/Resumption.md#counting-funded-resumes)
for the exact threshold and a replacement experiment. The
[stalled provider](../../Proofs/EncoderControl.lean) passes ordinary
replacement, and Lean proves it fails the additional progress law.

## Replay

```sh
python3 -B experiments/library-laws/mutate.py
lake env lean examples/LibraryLaws.lean
lake env lean examples/ProofCases.lean
```

The [script](mutate.py) builds the original proofs, makes temporary copies
and requires each altered library to pass ordinary V replacement. Each
existing Lean proof must then fail with the expected diagnostic. Other errors
also fail the experiment.

| Mutation | Example consequence | Expected proof failure |
| --- | --- | --- |
| Write the displaced word back during insertion | The incoming word can be lost | `Insert.CodeProof.resolved_eq` |
| Push zero instead of the supplied value | A push of 7 saves 0 | `Stack.push_certified` shows the zero write |
| Prefer the larger head in merge | Readers `[1]` and `[2]` yield `[2,1]` | `Merge.body` |
| Push zero back after the other reader finishes | The unmatched word is lost | `Duet.stepLinked` requires the saved word and sees zero |

These failures establish that the old proofs depend on the changed code.
A behavior-preserving rewrite can also invalidate a case equation.
[Append-only insertion](../../Proofs/InsertControl.lean) goes further by
proving that the replacement violates the law.
