# What a V result proves

Lean checks claims about the **typed program returned by elaboration**.
The command line runs the checks and formats their answers. The tables
below give the premises a reviewer must connect to a particular answer.
Names omit the `V` prefix.

## Review one claim

From the repository root after `lake build`, compare one execution with a
claim about every pool of at least 13 cells.

```sh
v=.lake/build/bin/v
"$v" trace examples/telemetry.v 71 13 2
"$v" check examples/telemetry.v
lake env lean tests/Audit.lean
```

1. Read the [pool](../examples/telemetry.v) and its [provider](../examples/lib/record.vlib).
   Check the three drops in order. The last array `[4,0]` records the
   first logged sample and the number of misses. The trace spends 71
   steps at 13 cells. The static estimate allows 97 steps and 33 cells.
   The header proof establishes that 71 steps suffice from 13 cells up.
2. Read [`Demand.seq`](../V/Resource.lean), [`Prog.run`](../V/Core.lean)
   and [`Prog.admit_iff`](../V/Admission.lean). Given valid primitive
   charges, every gate admits exactly when the receipt for that cell
   count fits the budget. A charged reservation refusal is an ordinary
   result of an admitted run.
3. Follow `namedCommand` and `checkGoal` in [Main.lean](../Main.lean) to
   [`Evaluate.verify`](../V/Scan.lean). Its successful return carries
   evidence that the reference sweep succeeded. [`Store.interval`](../V/Stable.lean)
   explains why the sweep may skip cell counts between allocation changes.
4. Read [`Parsed.header_sound`](../V/SourceClaims.lean) for the conclusion.
   The [axiom audit](../tests/Audit.lean) checks imported V, Proofs and Main
   declarations against `propext`, `Classical.choice` and `Quot.sound`.
   It does not check that a file expresses its author's intent.

## Pool commands

For named pools, [`Named.Parsed`](../V/SourceClaims.lean) records successful
header parsing and compilation of the root's pool tokens. `Parsed.compiled`
also assumes successful graph elaboration and `parsePool`. All the
`Parsed` results below refer to that fixed block. Structural files use
[`Source.check_sound`](../V/Source.lean) and
[`Verify.source_sound`](../V/Verify.lean) after `Source.check` succeeds.
Both frontends use the same typed block and receipt checks.

| Command | Evidence required and conclusion |
| --- | --- |
| `check` estimate | [`Block.quote_sound`](../V/Check.lean) bounds usage at every cell count. `Parsed.check_sound` needs `block.check b = true` and gives admission at that budget. A larger estimate can leave a cheaper run possible. |
| `check` with a header | `Parsed.header_sound` needs the parsed claim and a successful sweep for its goal. It proves admission and the requested observation at every size from the declared minimum. [`Claim.sound`](../V/Claims.lean) adds cell, frame and step settlement. The estimate and header are separate checks. |
| `run`, `trace` | [`Evaluate.run`](../V/Evaluate.lean) returns a receipt with the exact run and event history on success. Given a successful `Evaluate.fits` at that size, `Parsed.run_sound` proves admission, history and settlement. |
| `funding` | With the same receipt, `Parsed.funding_iff` characterizes admission by all three peaks. At fixed adequate storage and depth, the step peak is the minimum draw. |
| `verify` | A successful sweep gives `Parsed.verify_sound` at every size from the start. [`Verify.Holds`](../V/Verify.lean) requires admission plus any requested observation, either a prefix of the first drop or the exact ordered list of dropped arrays. |
| `explore` | A completed [`Evaluate.table`](../V/Scan.lean) gives the reference table. [`Profile.complete` and `exact_row`](../V/Profile.lean) cover every larger size. `Parsed.explore_iff` characterizes uniform funding, including inadequate storage. |
| `require` | A table starting at zero gives `Parsed.require_iff` via [`Profile.least_storage`](../V/Require.lean). It identifies the least sufficient threshold or proves none exists for the goal. |
| `compare` | Both tables must complete from the same start. The CLI also checks storage on both sides. No conflicts gives identical ordered drop data by `Parsed.compare_sound`. [`Profile.changed_outputs`](../V/Profile.lean) gives a witness for a conflicting pair. Each program needs its own funding. |
| `portable` | [`Block.portable_bound` and `Parsed.portable_sound`](../V/Portable.lean) bound the same compiled client under every typed procedure environment. A passing portable budget buys admission at that size and above. Delivery is outside this check. |

## Libraries and replacement

| Command | Evidence required and conclusion |
| --- | --- |
| Library `interface`, `check`, `price` | For elaborated definitions, [`Scalar.Helper`](../V/ScalarExpr.lean) carries proofs of cost, range and any exact formula. [`Loan.Func.sound`](../V/Loan/Program.lean) bounds work at the maximum input length and [`index_safe`](../V/Loan/Safety.lean) excludes invalid accesses. [`Stream.Func.work_bounded` and `bounded`](../V/Stream/Sound.lean) bound one pass and emissions when each reader fits the size. |
| Procedure `check`, `price` | Given a bound on logical input size, [`Procedure.billed`](../V/Provider.lean) covers dispatch, work and growth. [`Procedure.sound` and `obeys_declared`](../V/Pool.lean) cover the linked estimate and resolved exit clauses respectively. |
| `next`, `if fits` | Given a resolved method and sufficient size bound, its bill covers the method. [`Next.test_run`](../V/NextTest.lean) checks the actual handle size. [`Next.dispatch_sound`](../V/Next.lean) proves admission for a typed implementation with matching arguments and a sufficient budget. See L3 below. |
| `check NEW --against OLD` | [`Compatible`](../V/SourceClaims.lean) includes nominal types, public measure paths and methods, procedure conformance and a successful library check. [`Modules.against_sound`](../V/Replace.lean) and [`Named.conforms_sound`](../V/Provider.lean) give matching exports with the checked bounds, word formulas and procedure clauses. |
| `relink` | [`relinkGraphs`](../Main.lean) returns evidence of [`Relinked`](../V/SourceClaims.lean) for the loaded graphs and chosen path. [`Rewire.edges` and `unique_paths`](../V/Modules.lean) describe the substituted sources and their unique canonical paths. The provider selected in the rebuilt registry is compatible and both registries have the same client path and pool tokens. `Parsed.relink_sound` proves both satisfy the original header, including any exact drops, at every covered size. A headerless client has no delivery guarantee. |

[`Bound.fits_sound` and `Quote.publish`](../V/Loan/Compare.lean) justify
the polynomial ceilings for loans and streams. [Formula.bound_eval](../V/Stream/Formula.lean)
connects the stream's work and emission formulas to those same bounds.
The [public view](../V/Public.lean) renders the selected bindings and
their signatures. Text formatting remains outside the proof boundary.

[Amount.le_iff](../V/Amount.lean) characterizes comparison for independent
natural observations. `eval_join` proves pointwise maximum and `shift_ref`
connects successive changes to the resource algebra. The
[interval rules](../V/Interval.lean) and [storage proofs](../V/Extent.lean)
cover changes to length, width and spare.
[Analysis.loop_sound](../V/Iteration.lean) relates repeated analysis to
the interpreter, including loss of precision when its allowance runs out.
[Fact.check_sound](../V/Post/Split.lean) checks the provider's clauses.
[Fact.publish_sound](../V/Post.lean) justifies the caller's deductions.
[Post.possible_sound](../V/Post.lean) proves that filtering contradictory
numeric bounds retains every reachable result.
These theorems concern resolved observations. Numeric equality expands
into a lower and an upper bound. A sequence clause compares initialized
words directly. [Satisfies.contents_eq](../V/Post/Path.lean) gives list
equality on a reached result path. [Post.rebase_sound](../V/Post.lean)
transports the input origin through a call. [Clause.covers_sound](../V/Post/Compare.lean)
preserves these clauses under replacement.

## Data laws for library code

The [library proofs](Lean.md) cover stack push and pop, sorted insertion,
one pass of the merge stream and the [funded encoder countdown](Resumption.md#counting-funded-resumes).
Run `lake build Proofs` and
`lake env lean examples/LibraryLaws.lean` to review their claims.
[Signature.certifies_iff](../V/Refinement.lean) reuses the ordinary
contract of a matching provider. [Import.substituteWith](../V/Refinement.lean)
applies the link theorem to clients that require the additional law.
[View.sound](../V/Boundary.lean) relates the program with visible calls
to the ordinary linked execution, including usage. [OpenBody.sound](../V/Proof/Open.lean)
applies the same continuation transformer at these boundaries.
[Primed.fromDrain](../Proofs/Primed.lean) composes two levels of source calls
under a single provider environment. Its assumptions identify which
bodies stay in place and which selected procedures must satisfy extra laws.
These proofs depend on the included source text and V elaboration.
They do not verify the filesystem loader or establish an independent
semantics for the source language.

## Demonstrations

Run `v demo --help` for the commands below. Lean clients importing
`V` get the language without these examples. The executable imports
the demonstrations separately and includes them in the axiom audit.

`guarantee log` and `guarantee ingest` use evidence about [embedded
sources](../V/Examples.lean) at the supplied cell count. `Examples.log`
checks both sources at two frames. `Examples.reading` checks the exact
draw and drops at three frames. The [demo commands](../V/Demo.lean)
execute separate Lean programs.

| Command | Model and premises |
| --- | --- |
| `booking` | [`Booking.client_result` and `pool_result`](../V/Booking.lean) give the arrays and usage at four cells. |
| `log` | [`SampleLog.portable` and `funded`](../V/Retry.lean) require a conforming provider and at least five cells. Admission uses the stated draw and two frames. |
| `ingest`, `ingest-early` | [`Ingest.admitted_iff` and `profile_exact`](../V/Ingest.lean) characterize admission and the outcomes from seven cells for the chosen release order. |
| `codec` | [`Codec.encode_exact` and `decode_exact`](../V/Codec.lean) give data and work for the actual input length and previous word. |

## Proof boundaries

- **Source and CLI.** Filesystem resolution, lexing, name binding,
  [measure resolution](../V/Measure.lean), lowering and rendering are
  reviewed as code. There is no independent text semantics or theorem
  about printed output. A valid proof about a resolved path would
  survive a bug selecting the wrong path. [Generated parser tests](../tests/Measures.lean)
  cover products and sums up to three selectors deep around eleven terminal
  forms. The 935 paths include forwarded measures and exit tags.
  Five fixed declarations also have checked field equalities for every
  array or pending value. A parsed refusal clause implies equality of
  the initialized word lists for arbitrary input and output buffers.
- **Provider selection (L1).** [`Parsed.substitute`](../V/Portable.lean)
  requires `CoversCalls` for the compiled client. Each direct call
  selects the supplied implementation. [Completeness](../V/Static.lean)
  proves those bindings determine the entire linked client. The command
  `portable` proves admission even under partial rebinding. It does
  not require the user to supply a complete replacement.
- **Primitive edits (L2).** [`Edit.preflight_ok`](../V/Store.lean)
  requires an optional meter to accept exactly when the reference
  charge fits. The edit author supplies the underlying operation and
  its charge. Matching resource totals and prices alone cannot establish
  equal output data.
- **Resumption (L3).** [`Next.invoke_eq_dispatch` and `test_invoke`](../V/Next.lean)
  cover the linked procedure call on a resolved handle with packed word
  arguments. Identifying that method and staging those arguments from
  [source](../V/Pool.lean) remain elaborator responsibilities.
- **Cost model.** Steps, cells and frames measure V execution. They give
  no host time or memory guarantee. [Checker limits](Prices.md#checker-limits)
  can stop evaluation even for a funded program. An inconclusive search
  establishes no negative result.
