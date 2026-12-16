# Which guarantees does a caller rely on?

An owning function can choose a proof boundary at each call. Use `call contract` where a library must remain replaceable. Use `call` where a proof may rely on the linked implementation. The execution uses the same provider in both cases.

The [portable capture client](../examples/library/portable-retry.v) receives two arrays. It asks a provider to prepare space on the second, which comes back first. On success it fills the newly available slots.

```v
own fn markMissing(array, array, word marker, word width) returns (array, array)
prove { grant <= capacity + 2*width + 20, extra_cells <= 2*capacity + width, frames <= 3; } {
  call contract prepareCapture(width);
  match {
    Ready {
      first {
        reserve width;
        match { ready { fill marker; } refused {} }
      }
    }
    Full {}
  }
}
```

The shared declaration has these clauses.

```v
prove {
  grant <= capacity + width + 14, extra_cells <= 2*capacity + width, frames <= 2;
  on Ready spare first >= width;
}
```

The retry costs at most `width + 2` and takes no further cells. The dispatch, two matches and component selection cost another four steps. Adding those to the provider's budget gives the client's stated grant. The proof works with both an opaque ticket library and a direct reservation. Run `.lake/build/bin/v check examples/library/portable-retry.v` to see the inferred price, verified clauses and `uses contract prepareCapture`.

## What crosses the boundary

| Evidence | Ordinary call | Contract call |
| --- | --- | --- |
| Grant, peak cells and frames | Linked estimates | Explicit unconditional caps, including dispatch |
| Free cells sufficient for progress | Inferred allowance | Published `progress` allowance if present. Otherwise progress remains specific to the chosen provider. |
| Possible outcomes | Inferred paths | Every public top-level exit, or one opaque result |
| Facts about input words on return | Inferred path tests | Published implications on the selected exit |
| Spare slots and named measures | Inferred if no such clauses are given, otherwise limited to published minima | Published minima only |
| Net debit and retained growth | Separate inferred bounds | Optional explicit bounds, defaulting to the selected grant and peak |
| Amortized steps and slots | Inferred when supported | Only the published pair, including dispatch |
| Preservation of incoming ownership observations | Inferred when supported | Only declared lower bounds such as `spare >= input.width` survive |

The three unconditional caps `grant`, `extra_cells` and `frames` are required. A missing field yields a diagnostic even if the provider is cheap. Input-specific `when` proofs still check the supplier but do not cross this boundary. A provider can publish `net_debit` and `growth` independently. Write at most one budget line for an exit, with any subset of the five caps.

```v
on Full grant <= capacity + width + 10, extra_cells <= 0, net_debit <= 10;
on Full implies width > 0;
```

These two clauses make independent promises. A refusal can spend credits even though it acquires no cells. A refusal also rules out a zero-width request. The second promise lets the client prove that an expensive recovery path guarded by `width == 0` is unreachable. The [delivery example](../examples/library/portable-retry.vlib) uses the same rule for empty orders without any reservation. Currently the accepted comparisons are a word parameter equal to zero or greater than zero. A provider must prove each claim on **every compatible path**. If the checker finds no compatible path, it rejects the clause. A compatible path alone does not prove that an exit is reachable.

## Repeating a call through a contract

A grant based on entry capacity pays for one call. Using the maximum possible capacity after each call can charge for the same prefix again and again. If a helper repeatedly reserves slots on an owner, it can publish two additional bounds that add across calls.

The [direct provider](../examples/library/batch.vlib) allows six fixed steps per attempt. It needs only four. The [second provider](../examples/library/batch-ticket.vlib) spends the other two on a private ticket when the reservation succeeds. Both implement this declaration.

```v
own fn batch(array, word width) returns array
prove {
  progress with 0 free_cells;
  grant <= capacity + width + 6, extra_cells <= 2*capacity + width, frames <= 1;
  amortized steps <= 3*width + 6, slots <= width;
} {
  reserve width;
  match {
    ready { fill 7; }
    refused {}
  }
}
```

Write `amortized steps <= P, slots <= W;` once as an unconditional clause. Use nonnegative affine expressions in the word parameters. Both terms are required. The checker rejects a nonzero `capacity` coefficient because each call already accounts for its owner's state. The ordinary grant, additional cells and frame clauses remain necessary for a contract call. Publish progress for replacement.

- `P` includes dispatch. It bounds the charge after accounting for how much of the owner's prefix may need copying later. Use the ordinary grant to fund an individual call.
- `W` accounts for requested slots, even on a refusal or cancellation. It bounds the increase in logical length, which includes pending slots. A promise of `slots <= width` gives no minimum number of words appended.
- The [five inequalities](CoreLanguage.md#the-invariant-behind-the-grant) tie both terms to the same incoming and returned owner. They cover the gate before a refusal, immediate refunds, retained cells and copy overlap. Potential cannot be drawn or spent as pool credit.

The [wrapper library](../examples/library/portable-batches.vlib) calls each layer twice using `call contract` and publishes the result again. For every pair of calls, add their two step expressions and one tick for the wrapper's dispatch. Add their slot expressions. With entry capacity `C` and width `w`, the checker derives these prices.

| Attempts | Amortized steps | Slots | Grant | Extra cells |
| ---: | --- | --- | --- | --- |
| 2 | `6*w + 13` | `2*w` | `4*C + 3*w + 13` | `8*C + 4*w` |
| 4 | `12*w + 27` | `4*w` | `C + 12*w + 27` | `2*C + 12*w` |
| 8 | `24*w + 55` | `8*w` | `C + 24*w + 55` | `2*C + 24*w` |

For two attempts, the ordinary grant has a smaller coefficient on width. The summary also prints the independently proved `C + 6*w + 13` for that implementation. The wrapper can publish the amortized pair separately. At four and eight attempts the checker can prove that the new grant is no larger than the ordinary one.

```sh
.lake/build/bin/v check examples/library/batch-ticket.vlib --against examples/library/batch.vlib batch
.lake/build/bin/v check examples/library/portable-batches.vlib
.lake/build/bin/v trace examples/library/portable-batches.v
```

The [pool](../examples/library/portable-batches.v) starts with one word and 15 cells. Its draw of 108 covers setup (3), the eight-call grant (104) and cleanup (1). Two appends succeed. The direct implementation needs 53 steps at the call and returns six. With the ticket provider it needs 57 and returns six. The [replacement test](../tests/modular.py) checks both bills at five cell limits and compares the wrappers' public contracts.

Removing the clause from the provider leaves ordinary contract calls available. A wrapper that promises its own amortized pair can then fail to check. A linked call can still use the private derivation. To keep clients interchangeable, publish the same pair from both providers, even if one implementation can prove a smaller value. A private ticket can change freely inside the provider. Exposing that ticket in the signature would also subject it to the [port compatibility checks](#checking-a-replacement).

## How a measure crosses an opaque boundary

In the [booking example](Ownership.md#named-measures-on-opaque-owners), the caller learns one inequality when it gets a ticket and another when it releases the ticket. The same [proof checker](../V/LinearMeasure.lean) handles ordinary array spare bounds and named measures. It checks every compatible edge. A word bound uses the argument vector. An input bound places a fresh symbolic amount at just the specified [projection](../V/LinearMeasurePath.lean) and leaves argument words unknown. This prevents an unrelated word at index zero from standing in for the amount.

`MeasureProof.sound` proves that the resulting lower bound holds for a covered receipt. `MeasureProof.asSpare` recovers the specialized in-place retry proof for an exposed array and word bound. At a contract call, the [interface proof](../V/LinearInterfaceShape.lean) reconstructs only declared amounts, with no credit for retaining the original allocation. The proof uses the actual caller's input observations when instantiating `input.width`. Losing the observation loses the corresponding positive guarantee.

In [paired booking](../examples/library/paired-booking.vlib), `Bundle.data` and `Bundle.index` forward `Ticket.width` on different components. Both [ticket providers](../tests/paired_booking.py) support the same client after recompilation. A [checkpoint](Ownership.md#checkpoints) in the caller can check a published guarantee locally. It grants no access to the linked body.

A public name hides the field from V clients. The compiler still resolves that name against the type definition, and the Lean interface contains the resolved path. Ordinary substitution fixes the port representation. The [opaque check](#choosing-a-boundary-when-a-representation-changes) resolves the public name in each implementation. Arbitrary invariants, equations between sums of measures and exact functional behavior remain outside this rule.

## What remains available after a call?

A caller must fund the first call before its exit is known. A smaller debit or growth bound helps fund **subsequent** work. Both use the same [sequencing rule](../V/LinearEffect.lean).

| Resource | Required during the call | Upper bound on what remains in use when it returns |
| --- | --- | --- |
| Credits | `grant` | `net_debit` bounds the amount requested less the guaranteed immediate return |
| Cells | `extra_cells` | `growth` bounds the increase in the total footprint of the returned owners |

In the example above a refusal can request more than ten credits, yet leave the caller down at most ten. The checker proves `need ≤ give + net_debit` for every applicable receipt. It cannot count additional savings reported only at final settlement. The [retry test](../tests/residuals.py) needs five credits for the refused request before trying a smaller one. Claiming four fails at the provider. Promising only six fails at the caller.

For cells the obligation is `cells(output) ≤ cells(input) + growth`. A call can use substantial scratch and still promise `growth <= 0`. The [two-audit library](../examples/library/recheck.vlib) checks the same weights at two tolerances. At entry capacity eight the inferred extra space for both calls falls from 160 cells to 32 once the adapter publishes zero growth. The smaller footprint also reduces the second call's capacity-dependent grant. This aggregate bound leaves the distribution of space among owners unspecified. Use `spare` for a minimum on a particular owner.

For each exit the checker first selects its grant, peak and frame caps. It starts the debit and growth estimates at that grant and peak, then considers the unconditional debit and growth caps, then those for the exit. Each candidate must be no larger than the current estimate under coefficient-wise comparison. Incomparable expressions keep the previous estimate. Every written promise is checked, even when it cannot improve the caller's estimate.

## Evidence and limits

[The interface](../V/LinearContract.lean) is data. Its flow can be constructed without the provider body. The [shape proof](../V/LinearInterfaceShape.lean) builds a new observation of the output using the typed result, visible exits and declared measure paths. The [exit checks](../V/LinearExitFacts.lean) reuse the existing budget certificates and word facts. No hidden retention mark, path predicate or price is copied from the original flow.

* `Interface.accepts_of_checks` proves that the published flow covers every receipt covered by the implementation, for arbitrary words, input owners and free space.
* `Interface.substitute` proves equality of the call flows for any two implementations accepted by the same interface with the same typed ports and argument substitution. This includes the path transformations used by later proofs.
* `Interface.run_link` preserves the chosen implementation's receipt or failure under the same runtime gate. A pool can still require more frame capacity when the modular estimate is larger.

A mixed caller’s summary lists its direct contract and linked dependencies. A hidden dependency appears as `<private>` with its call mode and any reliance on linked progress. Follow helper calls to audit transitive dependencies. The ordinary linked analysis remains available by removing the modifier. Neither mode proves equality of returned data across providers. Allocation policy, ordering and data semantics require separate specifications or tests. The compiler still loads provider source to check conformance. There is no separately compiled interface file.

[Two negative controls](../trials/07-intake/CONTROL.md) and [the intake comparison](../trials/07-intake/development/README.md#checking-the-provider-boundary) show why the distinction matters. The [regression suite](../tests/modular.py) checks invalid contracts as well as successful substitutions.

## Composing a funded caller

Suppose a caller records an audit marker, tries to append a sample to a different array, and records a loss if the append fails. A replacement provider can take a different branch. Can the caller still use its original grant and frame reservation?

**Yes, for the typed compositions below, provided both implementations can make progress.** A bound on successful receipts alone leaves a hole. A body that always reports an internal error satisfies that bound vacuously. The [negative control](../Workloads/ReportCheck.lean) copies the entire caller flow onto such a body and proves that the replacement fails the stronger criterion.

1. [`Code.Responsive`](../V/Linear.lean) says that for fixed inputs and available space there is a covered receipt. Any credit check admitting every request up to the receipt's need produces that receipt. Each implementation can have its own receipt. A normal `full` return qualifies, even with zero free cells.
2. [`Code.Portable`](../V/LinearComposition.lean) requires equal flows and progress on both sides. `Portable.link` establishes it at a contract call from two responsive providers accepted by the same interface with the same typed ports. The relation composes through argument substitution, charges, calls, sequencing, branches, operations on either owner and paired execution. The [choice of paired or sequential analysis](../V/LinearTogether.lean) depends only on the flows.
3. [`Portable.funded`](../V/LinearAdmission.lean) specializes the original estimate to the arguments and input tags. Funding that grant at that depth suffices for both bodies. The replacement receipt satisfies the original flow and estimate. `Portable.certified` also lets the caller supply a grant from an active checked clause and retain all the bounds in that clause.

The sequencing proof accounts for resources at the point of reuse. For consecutive receipts `u` and `v`, the initial request is `u.need + max(0, v.need − u.give)`. Only immediate returns can pay the next request. The second operation sees the original free space plus the input footprint less the footprint returned by the first. Each proof follows its own intermediate owners and branches.

[`State.portable_call`](../V/Pool.lean) applies this to the pool's credit and frame checks. Once the pool has resolved the inputs, include word reads in the funding and dispatch in the body price. The theorem reaches the receipt returned by [the actual execution path](../V/LinearTransfer.lean). Binding the result to names and funding the rest of a pool schedule remain separate obligations. A grant for one exit alone cannot force that exit.

### What the compiler proves

The [ownership checker](../V/LinearChecker.lean) builds a [typed body with a progress proof](../V/LinearElaboration.lean) at each step. [`Code.Ready`](../V/Linear.lean) gives a sufficient number of free pool cells at entry, expressed in terms of the input footprint and word arguments. [`Function.fundedWithSpace`](../V/LinearAdmission.lean) and [`State.funded_call`](../V/Pool.lean) guarantee a covered receipt when the pool supplies that space, the inferred grant including dispatch, any argument read costs and the estimated frames. A charged refusal counts as progress.

For example, `v check examples/library/segmented-delta.v` reports these lines under `startSegmentedDelta`.

```text
  verified progress with 2 free_cells
  progress sufficient free cells 2
```

The first line is the public promise. The second is the inferred allowance and appears only when it is nonzero. Opening saves two words. Advancing [the encoder](../examples/library/segmented-delta.vlib) takes both old words before saving the new ones. Finishing only takes them. Both publish zero, so [`Function.funded`](../V/LinearAdmission.lean) applies at **every** free-space allowance. The [storage rules](ResourceFlow.md#free-cells-needed-for-progress) also cover nested calls, local bindings, loans and pairs.

The allowance is sufficient and can be conservative. The pool still checks the concrete execution. The [negative proof](../Workloads/Linear.lean) demonstrates that an open credit gate alone cannot execute `save` in a full pool. A different branch can succeed below the printed allowance.

### Publishing progress

Use a standalone clause in an owning function's `prove` block. The [block encoder](../examples/library/delta-block.v) calls an opaque session through two contract boundaries.

```v
own fn encodePair(SegmentedDelta) returns SegmentedDelta
prove {
  grant <= 93, extra_cells <= 0, frames <= 3;
  progress with 0 free_cells;
} {
  call contract advanceSegmentedDelta(1);
  call contract advanceSegmentedDelta(0);
}
```

The outer function opens the session, calls `encodePair` twice and closes it. Its two free cells suffice for the entire call. The [trace](../examples/library/delta-block.out) spends 197 credits with a peak of seven cells, five of which belonged to the incoming array.

The allowance accepts the same nonnegative affine expressions as `extra_cells`, including `capacity` and word parameters. The checker compares coefficients with the inferred allowance and substitutes arguments at each call. For example, `progress with capacity + 2*width + 1 free_cells;` becomes `capacity + 7` at width three. The promise holds for every input. There can be only one such clause, without a `when` guard or an exit prefix. The caller needs the promise before an exit exists.

**Provider replacement.** A contract call uses the published allowance even if the selected implementation needs fewer cells. A linked call uses the inferred allowance. [Two test providers](../tests/saved_words.py) promise one cell with identical receipt ceilings. One returns immediately. The other saves and takes a word. With one free cell, the same nested client spends three credits with the first and six with the second. At zero free cells only the first succeeds. The second cannot publish a zero allowance even when nobody calls it. A fallible reservation can publish zero because a charged refusal is a valid result.

[`Interface.Conforms`](../V/LinearContract.lean) combines receipt coverage with evidence of progress at the declared allowance. [`PortableAt.link`](../V/LinearComposition.lean) establishes a shared allowance and flow for two conforming providers. A wrapper can use `PortableAt.publish` to prove its own contract once for both implementations. [The nested proof](../Workloads/Linear.lean) checks the adapter's receipt bounds on just the first composition. [`PortableAt.certified`](../V/LinearAdmission.lean) reuses the original grant certificate and [`State.portable_callWithSpace`](../V/Pool.lean) connects the allowance to the pool gate. The earlier `Portable` relation is the zero-allowance case.

**Omitting the clause** keeps existing code working. Receipt bounds at a contract call still come from the declared interface. The compiler takes progress evidence from the selected provider, so replacing it can change the caller's allowance. [`Ready.substitute`](../V/LinearAdmission.lean) covers this case when the flows agree and the caller separately funds the larger of the two requirements. The checker reports `progress from linked implementation of f` under such a dependency, even when this particular implementation needs zero free cells.

## Checking a replacement

Keep a reference library and its dependencies fixed. Choose the word functions, fixed edits, owning functions and capped stream aliases the client will use. Before compiling any client, compare a candidate with the reference.

```sh
lake exe v check examples/library/sample-log-buffered.vlib --against examples/library/sample-log.vlib appendSamples
```

Both providers publish `progress with 1 free_cells;`. The [direct implementation](../examples/library/sample-log.vlib) can start with no free cells. The [buffered implementation](../examples/library/sample-log-buffered.vlib) saves the sample in a cell across the reservation and takes it back on either exit. Removing the progress clause or raising the allowance to two in a copy still passes ordinary checking. It fails the comparison, even in the absence of a client.

The comparison checks each whole library independently, then compares only the functions named after the reference path. Supply several names to check a group. Keep the reference source and imports separate from the paths being edited. Both libraries need valid implementations. There is no separate interface file format.

**Word functions**

The candidate takes the same number of words and its checked body price cannot exceed the reference body price. When the reference publishes [a word result bound](Language.md#bounded-word-loops-and-result-promises), the candidate must also publish one at least as tight. [`WordReplacement.result_le`](../V/Replacement.lean) proves the reference ceiling for every candidate input. A constant zero can satisfy a flag's upper bound of one while reporting the wrong condition. The [replacement tests](../tests/word_core.py) exercise this case and a caller whose reservation depends on the bound. The inferred price applies even if the reference declared a looser ceiling. [`WordReplacement.call_le`](../V/Replacement.lean) proves the same inequality after adding the costs of any common argument list. [`WordReplacement.spent_le`](../V/Replacement.lean) bounds the candidate’s actual path, including variable-cost arguments, by the original call price. A [guarded helper](Language.md#returning-early-from-a-word-function) can lose a saving on a particular input. Without an exact promise, a different answer can also change a caller's branches. Recheck the linked caller and test the behavior separately.

An exact promise changes the swap test. Run `lake exe v check examples/exact-words/compact.vlib --against examples/exact-words/reference.vlib remaining active advance`. The [candidate](../examples/exact-words/compact.vlib) may rename parameters and use a different formula if V can prove equality by argument position. The countdown costs at most five steps against seven, and the three-stride update costs six against 21. The flag must preserve both its ceiling and its dependence on the input. Returning zero always fails the latter test. Omitting the formula also fails, even if the implementation happens to be correct. [See the proof and its limits](Verification.md#how-an-exact-formula-reaches-a-client).

The [scan experiment](../experimental/generic/README.md) deliberately reverses the comparison while keeping its price.

```sh
lake exe v check experimental/generic/descending.vlib --against experimental/generic/order.vlib precedes
```

### Checking word replacements inside array code

```sh
lake exe v check examples/exact-words/compact.vlib --against examples/exact-words/scan.vlib --scan accumulate
```

Here `accumulate` names a public array function in the **reference client**. The candidate supplies word helpers. The command requires straight-line bodies for all counted loops. A conditional inside the loop, a fixed array call there, or a counted loop nested in another traversal prevents certification of the whole client. The command rebinds all word calls in every eligible counted index loop in that body, including loops inside either branch and loops reached after a helper call, reservation or append. This includes calls inside arguments and unselected arms of `select`. Each reference helper must have an exact result formula. V checks its candidate against the original call’s bound code, so a shadowing definition cannot stand in for a private helper. The candidate need only export the names used by those scans.

The example checks two scans and lowers the inferred body ceiling from `51*n + 10` to `34*n + 10`. The result and array contents agree at all lengths. The prices include initialization and continuations. They use the first-visit estimate and exclude caller dispatch and any padding in a declared budget. A growing routine must also keep its spare-slot ceiling. The [proof](Verification.md#relink-a-sequence-of-scans) covers refusal and the temporary storage of a resize. It applies to ordinary single-array routines. Streams and operations inside other traversal forms keep their own checking rules.

The command makes no file changes. Initializers, tests, ordinary statements outside counted loops and separately defined array callees retain their original bindings. A global change of imports can affect these too. A fixed scan can feed a [proved owning continuation](Verification.md#from-a-fixed-scan-to-an-owner) under a shared length-based price. The CLI does not infer this stronger relation for arbitrary owner source files.

### Compare two closed executions

`v compare LEFT.v RIGHT.v` admits both pools independently and compares each event in order. Here the direct and buffered providers agree on the data at all eight events. They spend 26 and 30 steps and peak at nine and ten cells respectively.

```sh
v=.lake/build/bin/v
dir=$(mktemp -d)
cp examples/library/sample-log*.vlib "$dir/"
sed 's/sample-log-buffered/sample-log/' examples/library/sample-log-pair.v > "$dir/direct.v"
"$v" compare "$dir/direct.v" examples/library/sample-log-pair.v
```

For a negative control, run the following from the repository root. The contract check passes. The final command fails at event 7, the first call to `serve`. The pending count at index zero is 3 in the reference and 0 in the faulty version. The return word alone would miss it.

```sh
v=.lake/build/bin/v
trial=trials/15-queue-service
dir=$(mktemp -d)
cp "$trial/ignore-limit.vlib" "$dir/"
sed 's/attempt-1/ignore-limit/' "$trial/ticks.v" > "$dir/changed.v"
"$v" check "$trial/ignore-limit.vlib" --against "$trial/attempt-1.vlib" serve
"$v" compare "$trial/ticks.v" "$dir/changed.v"
```

The [comparison](Verification.md#compare-two-closed-pools) is deliberately strict about action kinds, handle names and order, active owner variants, queue representation and buffer capacities. It compares intermediate data even when later discarded. It ignores expression spelling, source positions and differences in ledger charges. A changed action sequence can fail even if final application outputs match. A successful comparison applies only to those two executions.



**Fixed edits**

The reference and candidate must agree on the number of readers and word arguments and whether they return a word. Both must preserve destination length and capacity and finish without refusal or scratch. The [comparison](../V/FixedReplacement.lean) checks that neither the frame bound nor the work bound increases at any size. A reference that also exposes a word-dependent price needs a uniform `steps at_most` declaration for this check. Ordinary growing helpers still need an owning contract or capped alias for comparison.

The same resource check can accept a gather routine that returns zero on every call. Test the meaning of the result separately. A caller can take different branches or use a different grant after relinking. [Tests](../tests/replacement.py) cover cheaper replacements, changed results, a lost fixed guarantee and increased prices.

**Owning functions**

The default check compares the complete resolved types. For a rebuilt client using different private payloads, see [opaque replacement](#choosing-a-boundary-when-a-representation-changes).

* Word arguments are positional. Parameter names may change. Typed input and output ports, including payloads and the order of constructors, must match. The checker also follows nested types to preserve constructor visibility and named measures. A renamed measure can resolve to the same field and still break client code.
* Both sides must publish progress. The candidate may promise a smaller sufficient allowance if coefficient comparison proves it. Neither side can substitute the checker's private estimate for a public promise.
* Compiled receipt clauses and any amortized pair must agree, including exit budgets, implications and measure bounds. Normalized affine expressions can coincide despite different spelling. This conservative check can reject reordered facts or tighter budgets. It does not try to prove general logical implication.
* [`Replacement.portable`](../V/Replacement.lean) derives the existing `PortableAt` relation from two proofs against one reference contract. This establishes the same caller flow and a common sufficient allowance at that call. It does not guarantee the same exit, output data, actual bill or success of the rest of a concrete pool. Name collisions with unrelated imports and linked calls still require checking the client.

Try the [two-array client](../examples/library/sample-log-pair.v) with each provider. At nine cells the direct version appends four samples and removes the scratch item. The buffered one returns `Full`, then appends a single sample on retry and leaves the scratch item intact. See the [full experiment](Evaluation.md#writing-a-client-from-the-public-contract).

**Capped streams**

```sh
lake exe v check trials/10-print/B/gate.vlib --against trials/10-print/A/gate.vlib stage
```

Both sides must publish a `contract fn` with one reader. The checker compares the word arity, return kind, position of the word controlling growth, frame ceiling, refusal cap and step polynomial. Reordering terms and renaming parameters are fine. A smaller price can change a caller's grant or refund, so V compares polynomial coefficients in both directions. A private implementation with the right shape cannot stand in for a published contract. One command can check a mixture of owning functions and stream contracts.

[`Replacement.sameReceipt`](../V/CappedReplacement.lean) proves that the two compiled calls agree on admission, grant, guaranteed refund, frame bound, resulting capacity and scratch for the same owners, arguments and space. A predicate of that receipt transfers directly. The proof excludes actual spending, output length and data, including any returned word. In the [queue control](../trials/10-print/REPORT.md) a provider returning zero on every success passed this check and broke 22 schedules. A client that branches on the word can spend different amounts or take a different exit.

### Reading a call allowance

Run `lake exe v explore examples/library/sample-log-pair.v --cells 20 --draw 30`. The buffered version reports

```text
  call submitSamples need=22 spent=22 returned=0 pool_held=0
    sufficient grant=29 free_cells=14 frames=2
```

Change the import to `sample-log.vlib`. The call needs and spends 18. The sufficient figures stay the same because this wrapper calls through the same published interface, including progress. Both inputs at this call occupy four cells together. Subtract one to obtain the capacity index 3 in the wrapper's grant `capacity + 26` and progress allowance `2*capacity + 8`.

[The binding proof](../V/FundedBinding.lean) uses the [reported estimate](../V/LinearTransfer.lean) and the original input owner. The figures suffice for this dispatch when the input binding and output names are valid. A call that consults a linked implementation can give different sufficient figures after replacement. Even when the figures are common, the pool still has to pay for six steps of setup and two drops in this example. A draw of 37 covers the common allowance and these operations. A draw of 29 covers the buffered execution through the first drop only.

### Evidence from audited reports

The [typed report client](../Workloads/Report.lean) proves substitution at all three call sites for arbitrary responsive providers meeting one interface. The [test](../Workloads/ReportCheck.lean) takes both providers, their interfaces and the client bodies directly from the compiler, including their progress evidence. It uses the [trial providers](../trials/08-reports/REPORT.md) without inspecting the array helpers. Two providers, nine pairs of array layouts, three argument vectors and seven free-space budgets give 378 comparisons of data, capacities, receipt accounting and estimates.

Each compiled body has its own proof. The comparison with the typed client still tests the connection between the source translation and the general substitution theorem. Proving equality of the flows of arbitrary separately elaborated clients, changing port representations and establishing functional equivalence remain open.

### Why the rest of the pool needs checking

The [retry regression](../tests/readiness.py) exchanges two providers that enlarge different arrays. Both preparations request eight credits, spend seven, return one and leave five cells occupied. Their caller has the same checked bounds. The pool then creates a scratch array and asks for two more slots on A.

| Preparation | A capacity | B capacity | Retry while scratch is live | Minimum credits for the whole pool |
| --- | ---: | ---: | --- | ---: |
| Enlarge A | 2 | 1 | Refused, A stays `[9]` | 21 |
| Enlarge B | 1 | 2 | Succeeds, A becomes `[9, 8, 8]` | 24 |

The allocator doubles capacity on growth when that exceeds the requested size. Three free cells let the smaller A grow to three slots. The larger A needs four. Dropping scratch before retry restores success for both at 24 credits. A client needing guaranteed success can rely on [spare capacity](../V/OwnerObservations.lean) on the selected owner. The theorem `reserve_at_any_space_iff` shows exactly which requests succeed for every free-space allowance on an unchanged array.

### Choosing a boundary when a representation changes

The [booking library](../examples/library/booking.vlib) returns a `Ticket` through the public `Ready` exit. Its ticket contains a pending reservation. The [alternative](../tests/modules/provider.vlib) cancels the reservation immediately and keeps the array. Both export `Ticket.width`. In the first library this is the pending count. In the second it is the spare capacity, which can be larger. A caller can use the promised minimum in either build.

Choose the check according to how the caller uses the ticket.

| Boundary | Check | What survives |
| --- | --- | --- |
| The same concrete owner types cross the call | `--against REF NAME …` | Equal typed ports and call flows, with a common sufficient allowance |
| An opaque ticket passes from one operation to another in a rebuilt client | `--against REF --opaque order releaseTicket` | The named resource contract of each selected operation, interpreted in its own library |
| A wrapper acquires and releases the ticket internally | Rebuild the wrapper with each provider and use ordinary `--against` on the wrapper | A common typed contract on the wrapper's exposed ports |

Run the second check from the repository root.

```sh
.lake/build/bin/v check tests/modules/provider.vlib --against examples/library/booking.vlib --opaque order releaseTicket
python3 -B experimental/modularity/replay.py
```

The ordinary check rejects these two functions because the payloads differ. The opaque check accepts both. Select all the owning functions the client relies on. Each library uses one type environment across the selection. The [checker](../V/OpaqueReplacement.lean) follows public constructors and product components. At a private `linear` type it checks the nominal name and the existence of every reference measure. Private constructors, fields and forwarded projections may change. Word parameters remain positional. The usual rules for receipt caps, exit facts, progress and amortized budgets still apply.

The two calls illustrate why comparing names alone is insufficient.

1. `order` proves `on Ready measure width >= width;`. The left side names a ticket property. The right side denotes the caller's word argument.
2. `releaseTicket` proves `spare >= input.width;`. The checker resolves the incoming property using the same library that issued the ticket.
3. [Implements.retry](../V/OpaqueContract.lean) composes those inequalities. After a successful issue and a funded release, the array can accept the original width even with zero free cells. The retry still needs its own steps.

The [nested provider](../tests/modules/nested.vlib) moves the property through another private type, `Inner`. It needs one extra step at each operation, so the [test](../tests/opaque.py) gives both implementations the same larger caps. It also swaps two measure paths in a pair. Moving a claim to the wrong name fails even if the new projection happens to equal the old one.

**Rebuild the client and keep live owners in their original build.** This check supplies no conversion between ticket values. It proves resource promises per operation. Returned data, active exits, held credits and the cost of a subsequent pool schedule can differ. In the [split-call experiment](../experimental/modularity/README.md), one live ticket holds three credits and the other holds zero. A draw of 15 funds the second schedule only. A draw of 16 funds both.


The [adapter](../examples/library/prepare.vlib) illustrates the third boundary. Its `prepare` acquires and releases the ticket within a single owning function, so its caller sees only an array on either exit. Check `prepare` with `--against` after building the adapter twice. This establishes the resource boundary for that operation. The adapter explicitly exports `Room` and `prepare`. Its client can define its own `install` even if the ticket library has a helper with that name. Calling the ticket functions separately requires their own import and a check of that schedule.

In the example both adapters spend 12 credits. One needs 19 on entry and the other needs 14. A caller with 20 credits meets the published grant for both. A caller with 18 can run only the second implementation. The export list controls which names cross this boundary. The grant controls how much the caller has to fund.

[Scope resolution](../V/LibraryScope.lean) checks each dependency against the exports available in its own file. [Linking](../V/Library.lean) assigns private names only after examining every route to the root. A declaration that is also imported directly retains a single identity. [Two Lean theorems](../V/LibraryNames.lean) show that rewriting a definition rewrites precisely its collected references, including nested calls and contract targets. They cover the name transformation. Scope construction and the absence of accidental capture are exercised by [client tests](../tests/exports.py).

## How far the proofs reach

- [Replacement progress](../V/ReplacementProgress.lean) starts with a successful executable `Replacement.check`. The candidate supplies its own interface. Substitution through a sequence preserves the choice of prices, any verified amortized pair and an accepted public progress cap even when the inferred space requirement shrinks. The component lemmas also handle branches, sibling focus, products, locals, saved words and scratch space.
- [A funded binding](../V/FundedBinding.lean) starts with a resolved owning call, readable arguments, checked patterns, successful extraction and distinct output names fresh in the remaining store. [Pattern.put_iff](../V/OwnerPattern.lean) proves this one name check suffices for every possible payload. Under the funding, space and frame premises, `Plan.append` succeeds with the installed owners, guaranteed liquid balance, frame reservation and audited settlement. The [booking example](../TestSuite/FundedBinding.lean) instantiates the store and the funding prefix. [Plan.checked_binding](../V/CheckedBinding.lean) connects replacement to settlement for one contract call between arbitrary unchanged blocks. It uses only the original client’s space, work and frame premises. It assumes both client bodies resolve in their tables. The [linked examples](#from-source-declarations-to-settlement) discharge both lookup premises for two clients and all their inputs.
- [Array refinement](../V/ArrayRefinement.lean) compares two implementations on every buffer, argument vector and free-space allowance after admission. It preserves the returned word or refusal, contents, capacity and scratch, with no increase in work or frame depth. For a checked append wrapper, inlining and forwarding the result save one frame and either one step on refusal or three on success. The proof uses actual linked syntax trees. A successful resource-only `--against` comparison by itself says nothing about equality of results.

## From source declarations to settlement

The [linked binding proof](../V/LinkedBinding.lean) starts with this wrapper and two choices for `stage`.

```v
own fn stage(cell, array) returns (cell, array)
prove {
  grant <= 4, extra_cells <= 1, frames <= 1;
  progress with 1 free_cells;
} {}

own fn submit(array, word sample) returns array {
  save sample;
  call contract stage();
  take saved;
}
```

The other provider has the same declaration and body `{ save 0; take unused; }`. It temporarily holds another private word while the caller's saved sample is live. After drawing ten credits and creating an empty array, the pool calls `let a = call submit(a, 7);`.

| On this input | Empty body | Temporary cell |
| --- | ---: | ---: |
| Sufficient call grant, free cells, frames | 8, 2, 2 | 8, 2, 2 |
| Call work | 5 | 8 |
| Pool work including setup and final drop | 7 | 10 |
| Pool with only two cells | Admitted | Rejected at the second save |

[LinkedBinding.settle](../V/LinkedBinding.lean) proves the same allowance for **every** starting array and 32-bit sample. Add the cost of evaluating the argument to the eight credits. A literal costs zero. The expression `4294967295 + 1` evaluates to zero and costs three. The free cells are counted after the input and other live owners have taken their space. The theorem `below_allowance` checks the last row directly. With an empty array occupying one of two cells, only the direct provider fits.

### When the replacement takes a different exit

The second [linked client](../V/LinkedExit.lean) calls a provider that can refuse. The alternative body changes just `reserve 1` to `reserve 2`.

```v
own fn prepare(cell, array) returns reservation
prove {
  grant <= capacity + 8, extra_cells <= 2*capacity + 2, frames <= 1;
  progress with 0 free_cells;
} {
  take unused;
  reserve 1;
}

own fn submit(array, word sample) returns array {
  save sample;
  call contract prepare();
  match {
    ready { fill sample; }
    refused {}
  }
}
```

For any array of capacity `c`, either link can complete `submit` with **`c + 14` credits plus argument evaluation, one free cell and two frames**. The cell holds the saved sample. The provider releases it before trying to reserve slots. The call can complete even if the reservation fails.

Start with an empty array, sample 7 and two pool cells in total. The two-slot provider passes `--against` the one-slot provider. The sufficient grant is 14 in each case.

| Request | Exit | Credits needed on this run | Spent | Returned | Installed array |
| --- | --- | ---: | ---: | ---: | --- |
| One slot | `ready` | 9 | 9 | 0 | `[7]` |
| Two slots | `refused` | 9 | 8 | 1 | `[]` |

On refusal, the call spends eight of the nine credits it takes and returns one. The other five credits in the sufficient grant stay with the caller throughout. Lean checks the exit tags before the match, then the installed arrays and the call receipts in the pool audit.

### What the two proofs share

[ContractCall.refines_between](../V/SourceBinding.lean) uses a successful `Replacement.check` and unchanged operands to put the replacement between the same prefix and continuation. The continuation can branch on the public result. Each example proves that linking the source declarations produces exactly those blocks, including their progress requirements.

`OwnerAt` uses a single lookup for the executable body and the allowance displayed by `v explore`. The lookup covers every argument vector of the declared length. Given a well-formed binding at any pool prefix with sufficient funds, space and frames, `Plan.settle_links` uses the reference allowance to prove that either link installs the returned owners and settles the receipt.

The [cleanup theorem](../V/FundedCleanup.lean) extends the binding through a fixed suffix. For a bare array or a nested pair of arrays, reserve one more step per array before the call. Either link admits the drops in output order, spends exactly those steps on the drops and leaves the unrelated live handles intact. For `submit` the sufficient amount is now `c + 15` plus argument reads. The [proof map](Verification.md) shows how to inspect the assumptions.

The [sample log](Verification.md#check-a-client-with-a-retry) uses the same result with two contract calls. Instead of treating the whole retrying wrapper as one fixed block, `SampleLog.transfer` composes the calls for any two conforming providers. The linker proof identifies both compiled wrappers, so only the direct link needs a numerical allowance calculation.

These proofs start at declaration syntax trees. [CLI tests](../tests/linked_binding.py) also cover parsing, imports, a live sibling, computed arguments and cleanup. Later operations can depend on which array was returned. Proving that arbitrary unchanged source clients compile to related blocks remains open.
