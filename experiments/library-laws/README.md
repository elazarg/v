# Does a V library make a useful Lean object?

**Recommendation** — Keep executable V and its ordinary contract readable
on their own. Offer an optional Lean interface for data laws and a way to
inspect the two together. Defer a source-level `refines` declaration until
it can identify a particular law and make the relevant proof mandatory
when selecting a replacement.

## What changed

At `dcc5716`, the insertion proof rebuilt a typed program with explicit
products, sum distribution, dispatch and cleanup. The [new proof](../../Proofs/InsertProof.lean)
states what happens on the two results of a reservation. The kernel
checks that equation against a specialization of the same precondition
transformer used for client proofs. The file went from 130 to 71 lines.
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
  operations. Generating or displaying this equation remains the most
  useful authoring improvement to try.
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

## Replay

```sh
python3 -B experiments/library-laws/mutate.py
lake env lean examples/LibraryLaws.lean
```

The [script](mutate.py) builds the original proofs, makes temporary copies
and requires each altered library to pass ordinary V replacement. Each
existing Lean proof must then fail at the expected equation. Other errors
also fail the experiment.

| Mutation | Example consequence | Expected proof failure |
| --- | --- | --- |
| Write the displaced word back during insertion | The incoming word can be lost | `Insert.CodeProof.resolved_eq` |
| Push zero instead of the supplied value | A push of 7 saves 0 | `Stack.push_cases` |
| Prefer the larger head in merge | Readers `[1]` and `[2]` yield `[2,1]` | `Merge.body` |

These failures establish that the old proofs depend on the changed code.
A behavior-preserving rewrite can also invalidate a case equation.
[Append-only insertion](../../Proofs/InsertControl.lean) goes further by
proving that the replacement violates the law.
