# A core language for checked libraries

[Language](Language.md) describes today's syntax. The [implementation record](#fix-the-checker-before-widening-the-language) distinguishes shipped changes from remaining proposals.

**Keep the contract as the unit of review. Unify how blocks compose.** An author should be able to put a calculation under a guard, extract it into a helper or swap a provider, then predict which permissions, charges and exits changed. Start with ordinary stream branches and a reservation that must be closed on both paths. These exercise the two hardest boundaries, planning before writes and funding before refunds.

Three decisions follow from the code and the experiments.

1. **Use one library language with different permissions.** Pure expressions, borrowed edits and owner transfers need a common account of control and calls. Only some operations may duplicate their input, inspect a buffer, grow it or move an owner. Keep these restrictions visible in the types.
2. **Specify observable behavior independently.** A general composition theorem can discharge sequencing and control obligations many times. Every new primitive, lowering and optimized traversal still needs a local agreement proof. Put that proof next to the operation.
3. **Keep concrete pools and add a distinct portable guarantee.** Today's client may depend on the exact linked result. A portable client must fund cleanup after every permitted result. Replacing one check with the other would either lose useful programs or overstate the guarantee.

The [stream branch](#first-migration-experiment) now runs in the checker. The [reservation bound](#a-bound-that-survives-a-chain-of-calls) now applies to linked calls and [explicit contracts](Modularity.md#repeating-a-call-through-a-contract). The [implementation record](#fix-the-checker-before-widening-the-language) maps the problems to code and tests. The [order of work](#order-of-work-and-evidence) gives the criteria for further migration.

## What to preserve

| Property | Regression that should stop migration |
| --- | --- |
| A printed budget is enforceable. Tight failures explain the inequality. | [The encoder](../examples/library/codec.vlib) loses its `9*n + 1` bound or the one-step reduction loses the witness at zero. A witness against an estimate must be labelled as such. |
| A caller can afford each gate before the work it guards. | A rejected expensive helper executes. An argument is evaluated twice. A refund available only at settlement pays for cleanup during preflight. |
| A refusal is a charged result. | An atomic loan changes contents or capacity on refusal, delivers a result word, runs its success continuation or omits the planning charge. Earlier edits in a surrounding owner must survive. |
| Linear resources have identities and obligations. | A pending reservation can disappear, a read loan overlaps the writer, or a [duplicated sink key](Verification.md#follow-two-sink-keys) passes because its footprint is right. |
| Resource replacement and data equivalence are separate claims. | The [wrong log provider](../examples/sample-log/README.md) becomes evidence of data equality. An exact word replacement can change the returned word. |
| Lean checks successful derivations. | An added decision procedure admits an unverified answer, adds an axiom outside the [audit](../tests/Audit.lean), or turns exhaustion into acceptance. |

Be precise about what is public today. Direct array calls can reserve a padded declaration. An inline word helper with body `return x;` and a declared ceiling of 100 still costs two. The [probe](../experimental/core-language/probe.py) checks a wrapper whose argument read and return bring the total to four. [Word replacement](Modularity.md#checking-a-replacement) uses the inferred price. [Owning calls](Language.md#publishing-a-resource-contract) can depend on linked facts or explicit clauses. Changing those conventions silently would break the experiment.

## Where the common core belongs

The count of statement constructors mixes syntax, algorithms and proof choices. A merge cursor and a partition search deserve different invariants. An ordinary conditional should not require a new traversal algorithm.

- [Core.Program](../V/Core.lean) is polymorphic enough to *carry* state. Its `fork` runs both programs on the same input. Applying it to an exclusive owner would give both operands access to it. Its `primitive` accepts an arbitrary Lean function and a tick count. Wrapping a stream in one such primitive would leave its meaning and charge just as opaque.
- [Indexed instructions](../V/IndexModel.lean) already thread state through `Core.Model`, with `Core.Program` evaluating word subexpressions. [ScanSource](../V/ScanSource.lean) checks straight-line counted blocks against linked syntax. [Scan.simulation](../V/Scan.lean) and [shared control](../V/ArrayControl.lean) provide reusable induction and reachability rules.
- [Stream.Step](../V/Stream.lean) already composes a preview, an execution, their agreement, growth and two different work bounds. [Linear.Elaborated](../V/LinearElaboration.lean) carries a typed body and a separate progress proof. These address real differences in what a caller may assume.

Keep `Core.Code` for duplicable computations. Add a small typed command language alongside it. Resolve names, origins, operand roles and scopes once. Retain source identities through specialization. A useful design for the judgment is

```text
block(entry context) -> { exit label => output context and facts }
```

A context holds immutable inputs and mutable frame slots, a tree of live owners, loans on those owners, and scoped address and spare-slot facts. Each exit carries its own result kind, resulting context and resource summary. Owner and loan identities are static evidence. They need no new runtime cells. Introduce just the following common rules first.

| Rule | Local obligation |
| --- | --- |
| Read a word or test | Use the existing timed word evaluator on an allowed projection. Charge its actual path once per evaluation. Only read-only, duplicable projections may feed a fork. |
| Sequence or bind | Feed the fallthrough context to the suffix exactly once. Propagate return, refusal, break and next to their enclosing handler. Discharge local scopes on every exit. |
| Branch or match | Check each arm under its input facts. Require compatible live owners at each common continuation. Keep disjoint alternatives tagged, or weaken facts to those true on both paths. Charge the test and the selected arm. |
| Bounded visit | Snapshot the bound, preserve the loan and loop invariant at re-entry, and prove a per-visit charge or a potential inequality. A break keeps earlier edits. A nested break exits only its own visit. |
| Lend, acquire, close or call | Consume the required permissions once and restore the promised permissions per exit. Preserve the untouched context, including its held credits. Use the chosen linked or public interface at the call site. |

Share the rules incrementally. Specializations such as the straight-line indexed scan or prepared batch can remain when they have an agreement theorem and a measurable benefit. Keep the register machine accessible as a separately documented experiment. Pools still use register jobs, so moving files first would disrupt a real dependency.

Two precedents help delimit this choice. [Dijkstra Monads for All](https://www.microsoft.com/en-us/research/publication/dijkstra-monads-for-all/) relates computation to a separate specification through composition laws. V can use the laws directly in Lean without importing a new effect framework. [Cogent](https://www.trustworthy.systems/publications/papers/OConnor_CRJAKMSK_21.pdf) relates update and value semantics under uniqueness constraints. For V the relation must additionally preserve allocation failures, outstanding obligations and the points at which work is charged.

### The accounting law

Use the existing [credits](../V/Credit.lean), [receipts](../V/Owned.lean) and [effect bounds](../V/LinearEffect.lean) at different levels. For two successive realized receipts on one selected path, write `x ∸ y` for natural subtraction truncated at zero. Let `C0` be live cells on entry and `C1` live cells after the first operation. Peaks are additional to each operation's own entry.

```text
need     = need1 + (need2 ∸ give1)
give     = give2 + (give1 ∸ need2)
work     = work1 + work2
peak     = max(peak1, (C1 + peak2) ∸ C0)
frames   = max(frames1, frames2)
spent    = work - extra
returned = give + extra
```

Here `work` is the billed amount and `extra` is settlement-only savings. The balance includes credits held by the input and output owners. A nested call adds its own dispatch charge and depth. At the pool boundary additionally account for host draws, releases, burns and job slots. In a summary, bound the next grant by the previous **net debit** plus the next grant at the possible new capacity, taking the maximum with the first grant. Use the analogous growth shift for peak cells. Never add independent branch refunds or assume the cheapest exit.

For example, a first gate of 10 returning 3 immediately, followed by a gate of 5, requires 12. Even if another 2 come back at settlement, 10 cannot fund that prefix. This is the distinction between peak and residual consumption in [multivariate amortized resource analysis](https://www.cs.cmu.edu/~janh/assets/pdf/HoffmannAH12.pdf), extended with V's separate settlement boundary. The existing [funding theorem](../V/Funding.lean) already handles a fixed sequence of transfers.

## First migration experiment

[Step.branch](../V/Stream.lean) constructs a full `Stream.Step` from an arbitrary timed `Condition (Digit k)` and two steps. Both the preview and the writing pass can see the same input item and private words. The guard cannot inspect the partially written destination. A changing private word is fine because the step agreement includes the updated frame.

```text
maximum emitted words = max(yes.emits, no.emits)
prepared price        = test.cost + max(yes.price, no.price)
two-pass score limit  = 2*test.cost + max(yes.limit, no.limit)
```

The score includes destination potential. A prepared call executes one pass. An ordinary successful stream plans and writes. A refused ordinary stream pays for planning and the refusal. [Step.branch_immediate](../V/StreamBlock.lean) establishes equality of the entire step with `whenEq` for a literal equality and an empty false arm. The [executable check](../experimental/core-language/Branch.lean) compiles the predicate `x % 2 == 0` from an expression tree. On input 1 then 2 it emits only 2. The scan costs 16 planning ticks and 17 writing ticks, including the first growth. These figures exclude enclosing setup, exit and dispatch.

**A trade-off matters here.** The existing workaround saves the remainder into a local and uses the one-tick equality instruction. It checks at `19*n + 8`. The direct predicate costs six ticks per pass. The new step has limit 19 before the scan adds two per visit, so the straightforward lowering has rate 21. A simpler program can be more expensive. Keep the old route and price. Consider a separately proved comparison against an immediate operand only if the extra cost matters.

[The stream compiler](../V/ArrayChecker.lean) now resolves both arms into a [typed block](../V/StreamBlock.lean). A separate fold over plain words, output data, capacity and counters predicts the materialized result and the forecast. The agreement proof covers arbitrary input lists after expression resolution. It leaves parsing, slot lookup and the surrounding stream setup outside the theorem. A parity filter and a stateful guarded emitter exercise the same rule in the CLI.

### Which array restrictions should go next?

Use permissions and proved effects to decide which blocks compose. Keep the programmer's accounting model explicit, including any extra setup. [Futhark's array rules](https://futhark.readthedocs.io/en/stable/language-reference.html#in-place-updates) illustrate why a compiler must consider aliases when promising in-place mutation. V can start with whole buffers and lexical loans.

| Problem | General rule and negative control |
| --- | --- |
| Read a single array without declaring it mutable. Nest element loops. | Infer required access and check it against the signature. Permit repeated shared reads, including the same source in both loops. Price the inner scan at the outer visit. Reject a whole-buffer loan while a mutable element is live. A copied word can outlive its read. |
| Compute a dot product without two independent probes. | A scan of two readers up to the minimum length can bind a natural position with **two** in-bounds proofs. For an equal-length API require evidence or an explicit mismatch exit. Keep address identity tied to the buffer and length epoch. Reject reuse after resize and implicit conversion of a large cursor to a wrapping word. |
| Repeat a computed number of times. | Evaluate the bound once and charge it. Use a proved ceiling from a word result, literal, length or public word parameter. For a word-only function retain a finite constant ceiling unless the interface grammar is explicitly extended. Reject an unsupported bound with the missing fact. Test zero, early break and mutation of the source variable. |
| Bind locals in loops and results at the call. | Compile lexical frame extension and projection. Charge each initialization per executed visit. Distinguish assigning an existing slot from binding a fresh one. Bind results only on success. A zero-iteration loop or refusal cannot export an uninitialized value. |
| Reserve twice. | Add a counted spare permission and an explicit preallocation region. Prove the total requested space before committing changes, consume a slot per append, and price the final length. A second fallible operation after an edit violates the current atomic refusal contract. Use explicit owning stages for partial progress. |

Combining two reservations can change peak space, capacity, charges **and which requests succeed**. The [reservation control](../experimental/core-language/probe.py) starts with an empty array and fills each successful reservation with sevens. Refusal keeps the current array. The table includes the one-cell header and the work of creation and cleanup.

| Pool cells | One request for two slots | Two requests for one slot each |
| --- | --- | --- |
| 3 | `[7, 7]`, 8 steps | `[7]`, 11 steps |
| 4 | `[7, 7]`, 8 steps | `[7, 7]`, 13 steps |

The split version keeps its first allocation live while requesting the second. At three cells the second call requests five steps, spends four and returns one. Combining requests needs an explicit new operation or a proof that the particular rewrite preserves the promised behavior.

## A bound that survives a chain of calls

In defect 2 each level calls the previous owner twice. The original coefficients on entry capacity at levels one through four were 3, 15, 255 and 65,535. [Form.after](../V/LinearBound.lean) evaluates the next bound at entry capacity plus possible growth. If the growth coefficient is `a`, two copies give `a + a*(1+a)`. Starting at one gives `2^(2^i) - 1`. Even the bit length grows exponentially. Sharing identical expressions and limiting the number of alternatives in [Flow.compact](../V/LinearFlow.lean) cannot fix a materialized integer of this size.

The [new analysis](../V/LinearPotential.lean) follows the owner across linked calls. It uses a fact specific to [reserve](../V/Owned.lean). The buffer doubles only when its current capacity cannot cover the requested length. The [working example](Ownership.md#funding-repeated-reservations) exercises this rule on real pools. For the repeated call chain, let `C` be entry capacity and `n` the requested width.

| Depth | Attempts | Original grant | Current grant |
| ---: | ---: | --- | --- |
| 0 | 1 | `C + n + 4` | `C + n + 4` |
| 2 | 4 | `15*C + 11*n + 19` | Both the original grant and `C + 12*n + 19` |
| 3 | 8 | `255*C + 142*n + 39` | `C + 24*n + 39` |
| 30 | 1,073,741,824 | Exceeds the 4,096-bit limit introduced after `32f4e36` | `C + 3221225472*n + 5368709119` |

Each printed grant covers the same dispatch-inclusive receipt. For four attempts the grants cross at `n = 14*C`. With `C = 1024` and `n = 1`, the second grant gives 1,055 steps and the first gives 15,390. With zero capacity and positive width the first is smaller. [Potential.alternative](../V/LinearPotentialPrice.lean) keeps the extra proof on the implementation. Only explicit promises cross a contract boundary.

The last row checks a library. Executing a billion attempts would still require the work. The new estimate has a coefficient of one on capacity and coefficients with linearly many bits on the other terms.

### The invariant behind the grant

For each array take its logical length `l` to be its initialized length plus any pending width. Define `Φ = max(0, 2*l - c)` at capacity `c`. This counts the pending slots immediately so that filling them preserves both numbers. Cancellation reduces or preserves both, and keeps the capacity. A pair adds the components' lengths and potentials. A sum uses its active payload. A sibling's potential stays with it under focus. Nothing in the executable can draw this potential, read pending slots or use one owner's space twice.

An estimate carries two nonnegative affine forms in the scalar parameters. `P` bounds the amortized charge. `W` bounds the requested slots, including attempts that refuse or cancel. For a receipt with `need`, immediate refund `give` and additional cell `peak`, let `S` count all entry owner cells, including headers. A prime marks the state after the operation. [Bound](../V/Linear.lean) requires all five inequalities.

```text
need           ≤ P + Φ
need + Φ′      ≤ give + P + Φ
S′ + Φ′        ≤ S + Φ + 2*W
l′             ≤ l + W
peak           ≤ Φ + l + 3*W
```

**The refusal gate matters.** A request of width `w` uses `P = 2 + 3*w` and `W = w`. When growth is required, `c < l + w` implies `l ≤ Φ + w`. The gate asks for `2 + w + l` before learning whether the allocation fits. This is already at most `2 + 2*w + Φ`. The grant therefore needs no second allowance for the live prefix. The [earlier one-buffer experiment](../experimental/core-language/Reserve.lean) included that additional allowance. The new proof uses [the reference request rule](../V/ReservationSemantics.lean), with an arbitrary gate, and covers in-place, copied and refused outcomes.

**Why the intermediate capacity disappears.** Sequence adds the two pairs of forms. For the next grant use `need₁ + max(0, need₂ - give₁)`. The first two inequalities cancel the intermediate potential. Only the guaranteed refund is available here. For the next peak, use `S′ + peak₂ - S`. Substitute the third and fourth inequalities into the fifth to recover `Φ + l + 3*(W₁ + W₂)`. This includes overlap of old and new allocations. Branches take coefficientwise maxima. The test, match, focus and dispatch rules add their own charges.

At the interface `C = S - 1`, consistent with the existing owner price convention. [stock_le](../V/LinearPotential.lean) gives `Φ ≤ l ≤ C`. [The projection](../V/LinearPotentialPrice.lean) can thus use `C + P` for grant and net debit, `C + 2*W` for growth and `2*C + 3*W` for extra cells. In the repeated example an attempt includes a match and a dispatch, so `P₀ = 4 + 3*n`, `Pᵢ₊₁ = 1 + 2*Pᵢ` and `Wᵢ = 2^i*n`. Projection gives `C + 2^i*(5 + 3*n) - 1`. The checker retains the earlier component when it cannot establish that the candidate is no larger. At depth two this keeps the grant and tightens the peak from `23*C + 12*n` to `2*C + 12*n`.

### Which calls can use it

[Elaboration](../V/LinearElaboration.lean) attaches evidence to the exact compiled body. At a sequence where both halves can request slots, it considers each price component on every existing path. The original tags, branch facts, depth and progress proof survive. [Estimate.same_run](../V/LinearPotentialPrice.lean) proves equality for every entry state and gate after removing the proof fields from the result. It covers the entire receipt or the same error. Choosing better intermediate estimates can allow a subsequent proof to succeed.

The rules cover reservation, closing, tag injection, ordinary matches, tests, local words, focus on a product, the paired traversal and linked calls with argument substitution. [Reorders](../V/LinearReorder.lean) preserve the sum over the permuted leaves. [Side matches](../V/LinearDistribute.lean) preserve the sum over the active payload and its sibling. Both feed the same zero-cost structural rule before the ordinary instruction charge.

A [fixed edit](../V/LinearLoanElaboration.lean) on one buffer with a discarded result preserves the estimate when its selected price is affine in word arguments alone. The receipt preserves length and capacity, so both sides have the same potential. The loan adds its full entry price to `P` and zero to `W`. A scan bounded only by capacity, a loan binding a result and a growing loan still drop the estimate. Ordinary inference and the coefficient limit still apply.

A provider can [publish the relation](Modularity.md#repeating-a-call-through-a-contract) by giving upper bounds for `P` and `W`. [Budget.check](../V/LinearAmortized.lean) checks these against the implementation including dispatch. A `call contract` receives only the declared pair, with its arguments substituted. A provider that omits the clause supplies no estimate at that boundary. The [regression](../tests/core_language.py) checks the same depth-30 grant with explicit clauses and contract calls at every layer. Omitting the pair and using only ordinary caps on the first two calls still reaches the limit at level 12.

[Replacement](../V/ReplacementProgress.lean) preserves the pair, the choice of prices during composition and the ability of a wrapper to publish its original pair. The proof fixes the typed input and output ports. A provider can change how it stores a pending reservation internally. When the owner itself crosses the boundary, [opaque comparison](Modularity.md#choosing-a-boundary-when-a-representation-changes) proves the named resource promises for each private type separately. The [retry theorem](../V/OpaqueContract.lean) connects two calls through a measure resolved within one library. A general proof for arbitrary clients across different types remains open.

Three results informed the design.

- [Hoffmann, Aehlig and Hofmann, Multivariate Amortized Resource Analysis, §3.4](https://www.cs.cmu.edu/~janh/assets/pdf/HoffmannAH12.pdf#page=11) use pairs for the maximum requirement and remaining resources. V keeps those quantities separate at each admission gate, and also distinguishes savings available only at settlement.
- [Haslbeck, Verified Quantitative Analysis of Imperative Algorithms, §5.5](https://www21.in.tum.de/~haslbema/documents/haslbeck2021thesis.pdf#page=85) verifies a doubling array with amortized time credits. V must also handle multi-slot requests, refusal while old storage remains live and a pending run that can be cancelled.
- [Lian and Wang, Automatic Linear Resource Bound Analysis for Rust via Prophecy Potentials](https://arxiv.org/pdf/2502.19810#page=3) account for potential at the beginning and end of a mutable borrow. This suggests a test for future V loan rules. A borrower must justify the potential it leaves in the returned owner before a continuation relies on that potential. A bound on final capacity alone cannot do this.

## Independent meanings for owners and pools

**Implemented.** [ReservationSemantics](../V/ReservationSemantics.lean) checks the compiled reserve, fill and cancel operations against rules over words, capacity, pending width and counters. Agreement extends to sequencing, matching on a reservation, fixed charges and direct calls on one buffer. [Source.library_adequate](../V/ReservationLibrary.lean) connects the ordinary compiler to a unique reference meaning for each declaration in a [single-buffer library](../V/ReservationBlocks.lean). This covers repeated requests, nested matches in either arm order, single-tick word tests, [scalar locals](../V/LinearCountProof.lean), [fixed loans](../V/ReservationInputs.lean) that discard the result and helpers that take or return a pending obligation. The loan rule shares the linked array implementation and computes the owner charges and gate separately. Contract calls use the actual provider's behavior, even when inference hides its implementation.

[Plan.reservation_binding](../V/ReservationBinding.lean) connects one call from a pool to that source meaning. Given checked patterns and arguments, the model uses the pool gate and compiled frame bound. It predicts admission or the same gate error. On success the proof identifies the installed data, remaining handles and balances before and after settlement. Funding depends on the requests along the executed path, including any request that returns a refusal.

[PoolSemantics](../V/PoolSemantics.lean) derives an execution of the whole pool from a successful source check for draw, release, burn, array, move, literal push and drop. Each prefix must fund its own request. The derivation starts from the host budget and an empty store and ends with no live handles and a balanced ledger. The [verification guide](Verification.md#meter-owner-and-pool-operations-independently) gives the exact premises and shared observations.

**Remaining work.** Extend the library proof to locals with word calls, checkpoints, growing and result-bearing loans and multiple owners. The main question is whether a complete linked program has the specified behavior, including the first gate that can fail.

Use [WordSource](../V/WordProgram.lean) as a model for where the theorem begins. Define a small reference evaluator over **linked statements** in Lean with plain data and an ordered event record. It can share word primitives, the documented charge schedule and resolved names. It must compute the exits, memory transitions and gate sequence itself. Calling the compiled operation and projecting its receipt would make the most important comparison circular.

1. Extend the source judgment to products and focus. Include owner identity in the observations so permutation and named tags can be checked through each continuation. Separate an agreement proof about a linked implementation from a guarantee that survives replacing an opaque provider.
2. Compose the single-call result with the whole-pool rules and cover pool branches. Thread a finite map of handles, a host balance, liquid balance, held amounts and absolute cell peaks. Check each prefix directly. Use [Receipt.demand_seq](../V/OwnerObservations.lean) and [State.admit_iff](../V/Pool.lean) to connect these observations to receipts. [The Python model](../tests/owner_machine.py) gives a differential oracle for the overlap. Extend it for branches and deferred savings.
3. Relate each source event to the installed output, live obligations and public balances. Include payloads, sink identities, order of accesses where observable, charged work, deferred savings, peaks and return values. Compare allocation refusal separately from failed admission. Prove identity preservation for successful compiler outputs through general reordering and conditional routing. Keep host checks.

For each supported fragment, successful compilation plus the entry premises should imply that source evaluation terminates, agrees with the compiled execution and satisfies the published bounds. For concrete preflight, also prove the first failed gate and its prefix agree, so a refusal cannot be retroactively made cheaper. A stronger simulation is needed for optimizations that change actual costs. State the allowed price change explicitly. Parsing, name resolution and native execution remain separate proof boundaries until linked by their own results.

### Two pool questions

| Question | Proposed contract |
| --- | --- |
| Will this closed scenario run? | Keep `v check` and identify the result as concrete preflight for the selected provider, input and limits. Continue to validate call shapes in skipped arms. Preserve `trace`, `funding` and `explore`. |
| Does this client work for every conforming provider? | Add an opt-in check, provisionally `v check --portable`. Print its assumptions, sufficient funding and residual obligations. Never silently fall back to a scenario when a proof is missing. |

For the second question, first check both arms for handle types, moves, fresh names, required cleanup and agreement of the live context at joins. This structural check alone says nothing about funding. Then propagate an abstract state with intervals for lengths, capacities and words, upper bounds on occupied cells, slots and frames, and lower bounds on available host and liquid credit. Keep alternatives separated by exit as long as useful. A join weakens facts and keeps the worst demand. If a branch is discarded, require a proof that it is unreachable under the advertised assumptions. After compaction, unknown facts cannot discharge obligations. [Verasco](https://compcert.inria.fr/verasco/) is a precedent for proving abstract transfers sound against a concrete semantics.

A singleton array with a missing drop is a useful distinction. A purely structural check can flag the two different live contexts. A value-sensitive analysis may prove the leaking arm unreachable when the length is known to be one. The decisive test is an **unknown** returned flag. Have two providers satisfy the same bound and return different flags. A client that drops the owner on just one result must fail the portable check. A client that cleans up on both results must also cover the more expensive cleanup without private savings. Then change the flag to an exact promise and test whether the unreachable arm can be eliminated.

Start from [one binding and its drops](../V/FundedCleanup.lean) and the [sample-log retry](../V/SampleLog.lean). Generalize to a continuation selected by a returned word. Quantify over every implementation satisfying the published clauses, including progress. If the interface cannot bound a subsequent access, report the missing length or value fact. A successful check promises funded completion and closure under those assumptions. Equal data or the same exit requires an additional behavioral promise.

## Fix the checker before widening the language

The [regression suite](../tests/core_language.py) exercises nine families of failures found at revision `32f4e36`. Limits below are checker policies. They never lower a program's advertised grant to make it fit.

| Review | Implemented change | Boundary and control |
| --- | --- | --- |
| 1, 4, 8 | [The scanner](../V/Parser/Tokens.lean) works on slices. CR, LF and CRLF each end a comment and advance one line. It checks token boundaries, nesting and digit count before numeric conversion. | The five-million-parenthesis and 200,000-digit cases fail with ordinary diagnostics. These checks cover delimiters, individual arithmetic chains and imports. Other recursive analyses still need their own work budgets. |
| 2 | [Owner elaboration](../V/LinearStages.lean) checks each inferred grant, debit, growth, peak, amortized pair and required space at composition and stage boundaries. A coefficient beyond 4,096 bits rejects the derivation. | The [amortized rule](#a-bound-that-survives-a-chain-of-calls) checks both linked and modular chains through `f30`. Using only ordinary contract clauses still stops at `f12`. Arithmetic stays exact. |
| 3 | [Port equality](../V/Linear.lean) tests physical sharing again inside pairs and constructor rows. Negative cases still need structural evidence. | Equal products with 40 shared levels and a mismatched sibling are both tested. Independently allocated graphs may need canonicalization, as in [replacement](../V/Replacement.lean). |
| 5 | [Pool binding](../V/WordLink.lean) looks up the number of readers in the visible signature. [Expression linking](../V/MapExpressions.lean) puts any remaining provisional names into the word list, including in nested continuations. | Test both operand orders, an expression starting with a variable, a reader named `word`, imports, explicit markers, wrong arity and output aliasing. |
| 6 | [Normalization](../V/WordNormalize.lean) orients comparisons before the zero and one rules. Reversing an inequality also reverses its operator. | Symmetric equality and `0 < x` now prove. Reversing strict order without flipping the operator fails. |
| 7 | A [refusal reason](../V/Refusal.lean) travels from cursor construction through guard wrappers and transfers to the audit event. Trace, comparison and exploration use that event. | The common fallback decision is unchanged. [Guarded commits](../tests/heartbeat.py) report `short`. An unsuccessful append still reports `full`. |
| 8, locals | [Form.pass](../V/LinearBound.lean) skips zero weights with proofs for evaluation and [replacement](../V/ReplacementProgress.lean). [atExtended and Operand.close](../V/LinearBind.lean) use constant-time indexing and substitute individual facts directly. | The 400-local control still costs 801. Walking every remaining slot on each scope exit is quadratic for sparse frames. Dense substitution needs a separate representation. |
| 8, quotes | [VisitSum](../V/VisitSum.lean) recognizes products of affine factors. The proof uses a telescoping sum of squares, a special case of [sums of powers](https://dlmf.nist.gov/24.4#iii). The optimized function equals the original recursive sum for every cost. | The ten-million-visit quote checks against an independent integer formula with no timing threshold. Higher powers and products with bit lengths can still use the per-visit fallback. |
| 9 | [Declaration passes](../V/Diagnostics.lean) collect up to eight failures per pass, skip dependent declarations and discard incomplete tables. The [owner parser](../V/Parser/Ownership.lean) records statement lines through nested blocks and generated argument bindings. The [checker](../V/LinearChecker.lean) keeps the innermost failing site. The CLI uses `path:line` for local and imported files. | [Parser recovery](../V/Parser/Pool.lean) collects up to eight syntax errors across balanced declarations. It checks independent declarations after a parse failure only when no imports need resolution. Lexical errors, unmatched braces and scope errors can still stop a pass. Individual expression ranges and typed reasons for failure remain open. |

The general cost comparison also uses [BoundSearch](../V/BoundSearch.lean) to check small prefixes and shifted tails. Preserve that separation between proposing evidence and checking it at every size.

### Replace repeated symbolic substitution

At revision `32f4e36` the equal-arm control in [probe.py](../experimental/core-language/probe.py) exhausted proof search at sixteen branches. Caching a shared continuation helps identical arms but still substitutes different expressions into the suffix for each path. [Flanagan and Saxe](https://www.cs.ucla.edu/~palsberg/course/purdue/cs661/F01/papers/flanagan-saxe-popl01.pdf) analyze this source of exponential verification conditions.

[Forward.explain](../V/WordForward.lean) now runs on resolved source. A persistent vector holds one immutable expression per slot. An assignment substitutes those references into its right-hand side. Joining arms keeps equal entries and selects between the others. The common suffix runs once on the merged frame. A separate exit bit and value preserve early returns, `next` and `break`. An active bit masks later writes after a break, including under a nested repeat. [Lowering adequacy](../V/WordLowering.lean) connects the result to executable code on all inputs.

[The regression suite](../tests/core_language.py) proves 4,000 variable increments, 4,000 doublings through wraparound and 1,000 one-sided branches. Each also has a false contract. [Other controls](../tests/word_exact.py) distinguish a counterexample from an inconclusive proof and exhaust the limits with a billion visits and repeated squaring. Only a proof satisfies the declaration.

The [same bottom-up pass](../V/WordAffine.lean) simplifies each new node of a local and each node of a claim, including arguments of division, remainder, minima and comparisons. Reading a local reuses its simplified term. A fallback restricts both expressions to each outcome of one guard buried under other operators. [Unsigned upper bounds](../V/WordRange.lean) can settle comparisons such as `x % 4 < 4`. A possibly zero divisor only gives the dividend bound for remainder. [Literal controls](../tests/word_exact.py) inline locals into 500 generated claims and check nearby false claims separately.

Sharing is local to a frame. The checker still merges every slot and bounds the size of expanded terms before traversing them. A small shared graph can exceed that bound. Further work should track liveness and retain graph identities during polynomial comparison. Any future SAT fallback would need to deliver replayable evidence under the [axiom audit](Verification.md) and preserve total word division and remainder.

## Surface, linking and target costs

**Owner names.** Build on [named slots](Ownership.md#named-owner-slots), [route lookup](../V/OwnerLabelProof.lean) and [permutation evidence](../V/LinearReorder.lean). Resolve labels against the typed input, output and each public exit, including measure clauses. Keep labels across a loan only with evidence that the named projections are restored. On a layout change, require an explicit rebind or carry a proved permutation. A stale label should identify the operation that invalidated it. Keep positional syntax readable and test that a named version compiles to the same paths and charges. Decide whether public names are part of replacement compatibility before exporting them.

**Words.** Keep eager `select`, wrapping arithmetic, `x / 0 = 0` and `x % 0 = x`. Add a diagnostic for literal zero divisors and use a branch when only one arm should run. Hexadecimal literals now share the existing range checks. Add bitwise operations with an independent 32-bit specification, charge table, range rule, prover treatment and backend tests together. Specify oversized shifts explicitly before lowering them. For short-circuit conjunction and disjunction, evaluate the left side once, charge the selected path and produce a zero-or-one word. Defer chained comparisons until single evaluation of the middle operand and its price are specified.

**Separate compilation.** [Library.loadBundle](../V/Library.lean) already retains module units and defining scopes. `Loaded.linkPool` flattens declarations and resolved word calls contain closed code. Start with one exact word provider and one client checked against a typed import slot. Record stable module and declaration identities, public type graph, visibility, parameter roles, resource model version, charged price, result clauses and proof obligations. Add exit, debit, growth and progress clauses for owner imports. Mark any use of private inferred facts or inlining as body-dependent.

Prove that instantiating a checked client with any satisfying provider preserves precisely its imported promises. Compare with the existing flat linker on diamond imports, private-name collisions, changed contracts and two valid providers. Reject stale or mismatched artifacts. A digest can locate a cache entry. Replay a checked certificate or validate a kernel-checked module before relying on it. [Lightweight Verification of Separate Compilation](https://people.mpi-sws.org/~dreyer/papers/sepcompcert/paper.pdf) motivates starting with a linking theorem for one compiler. Caching parsed files alone cannot establish substitution.

**Machine cost.** Keep V steps stable. The [RV32 editor](../experimental/rv32/README.md) has a source grant of 455 and a measured dispatch window reaching 560 instructions including instrumentation. Neither number gives a cycle bound. Follow [CerCo](https://homepages.inf.ed.ac.uk/bcampbe2/cerco/fopara13-author-final.pdf) for a separate experiment. Preserve labels across lowering, cover each loop and exit, and bound the instructions between labels. Start with one complete fixed visit, proving address, data, branch and charge correspondence. Report target, toolchain and assumptions separately. A hardware deadline would additionally need models of memory, timing and scheduling.

## Order of work and evidence

| Order | Deliverable | Proceed when |
| --- | --- | --- |
| 1 | Correct the input, refusal and lookup defects. Add bounded checker work and cost diagnostics. | The nine defect families have positive and negative controls. Ordinary examples keep their contracts. Oversized inputs fail cleanly before expensive construction. |
| 2 | Generalize stream steps and add their independent source evaluator. In parallel, validate the reservation summary against compiled owner code. | Two unrelated clients share the new branch rule. Old guards have equal receipts. Repeated reservations produce small checked bounds without losing refusal or credit behavior. |
| 3 | Introduce shared command rules as the second use appears. Extend typed owner names and independent owner and pool semantics. | A borrowed edit and an owning continuation use the same control laws. The model catches a duplicated sink, a stale position and a premature refund. Retire a specialized compiler path only after proving agreement. |
| 4 | Check a portable continuation under two different providers. Then extract the separate interface. | Both providers run with one sufficient allowance. Skipping cleanup on one possible result fails. A resource-compatible data fault still requires a behavioral claim to exclude it. |
| 5 | Expand operators and backend evidence as clients need them. | Each feature has source semantics, a price, a proof boundary and a counterexample to an invalid use. Target observations remain independently reproducible. |

For changes to the public rules, follow the [evaluation protocol](Evaluation.md). Give a fresh author the public contract, ask for the exit, data, grant, refund and cleanup prediction before execution, and retain the first discrepancy. Include one perturbation that changes only funding and one that changes only data. Compare rejected programs, weakened bounds and increased annotations alongside newly accepted programs.

### Reproduce the studies

From the repository root with the pinned toolchain, run

```sh
lake build
lake env lean experimental/core-language/Branch.lean
lake env lean experimental/core-language/Reserve.lean
python3 -B experimental/core-language/probe.py
```

The [probe](../experimental/core-language/probe.py) uses temporary files and reports current behavior, including expected rejections. At revision `32f4e36`, median wall times of three fresh processes including startup were approximately as follows. Timings are diagnostic, never pass criteria.

| Control | Smaller | Middle | Larger |
| --- | ---: | ---: | ---: |
| Shared type depth 18, 20, 22 alone | 10 ms | 8 ms | 9 ms |
| Same depths inside a pair | 29 ms | 92 ms | 267 ms |
| Owner locals 40, 80, 160 | 23 ms | 83 ms | 541 ms |
| Direct quote at 10k, 100k, 1M inputs, linear helper cap | 19 ms | 11 ms | 12 ms |
| Same quote with a quadratic cap | 18 ms | 17 ms | 52 ms |

After the changes, the same three paired types took about 7, 8 and 8 ms, the locals took 7, 8 and 11 ms, and the quadratic quotes took 7, 8 and 7 ms. [The regression suite](../tests/core_language.py) also checks larger inputs, including the five-million-parenthesis case. It checks results and exit status instead of requiring these timings.

For further profiling count visited node pairs, generated terms, coefficient bits, substitution entries and fallback iterations. Keep `lake test`, `lake env lean tests/Audit.lean`, the [selection checks](Roadmap.md#integration-and-experiments) and `bash tests/replay.sh` as integration checks. The main audit covers imported V and Main declarations. Check the standalone studies separately.
