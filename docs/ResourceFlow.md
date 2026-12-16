# Resource flow through sums and products

A function can return either a funded ticket or the original array. The caller needs to know which owner it recovered and how much of the entry grant it can spend next. V keeps the two answers together all the way through a match.

The source can choose [a contract boundary](Modularity.md). An ordinary call composes linked paths. A contract call constructs new paths from the public exits, verified caps and declared postconditions. Both feed the same composition and branch rules.

The [parcel audit](../examples/library/audit.vlib) is a useful test. Its last call operates on a report and two shortlists, with the original weights still live beside them.

```v
owners (summary, weights);
focus summary { call summarize(tolerance); }
match summary {
  ok    { wrap Audit.Ready; }
  short { wrap Audit.Short; }
}
```

The report loan needs five steps when the destination has too few initialized fields. Charging the maximum scan price to both arms loses that fact. Here are the bounds from `v check examples/library/audit.vlib`, with `c` equal to the incoming owners' total cell count minus one.

| Exit | Entry grant bound | Net debit bound | Additional cells |
| --- | ---: | ---: | ---: |
| Ready | 385c² + 519c + 51 | 385c² + 519c + 51 | 3c |
| Short | 385c² + 339c + 33 | 385c² + 339c + 33 | 3c |
| LowFull | 77c² + 113c + 11 | 10 | 0 |
| HighFull | 385c² + 339c + 23 | 77c² + 113c + 22 | c |

The first two exits previously had the same bound. The difference of `180c + 18` is the excess scan allowance removed on short reports. Both selectors still run before that check. These are general bounds on each exit. A caller that cannot predict its exit needs to cover every possible path. Concrete pool admission knows more about the particular lengths and available space.

A second example illustrates the memory effect. In the [stereo recorder](../examples/library/duplex.vlib), the right reservation can fail after the left grew. Cancellation returns the left buffer with its new capacity. On refusal the inferred peak above entry fell from `5*c + 3*count` to `max(2*c, c + count)`. For the [two-channel test](../tests/duplex.py) at `c = 3` and `count = 2`, that reduces the extra allowance from 21 cells to six. The actual peak for a right-side refusal is three extra cells. The remaining gap arises because a focus can still be priced against the whole pair.

## The common rules

**Values and alternatives.** A [port](../V/Linear.lean) describes the owned value. A product contains both owners and a sum contains one active payload. [Footprint](../V/Owned.lean) adds the cells and held credits of product components and measures only the selected summand. Linear use comes from consuming the input context and producing its unique successor. A number in a price formula cannot be used to create a live credit. The surface language still passes step balances implicitly. A general dependent sum over arbitrary program values remains outside this implementation.

**Exact credit transfer.** [Credit](../V/Credit.lean) describes the liquid part of a transition. For an admitted transfer `x`, the next balance is `fuel - x.need + x.give`. To run `y` after `x`, the caller needs

```text
x.need + max(0, y.need - x.give)
```

The first grant is always required. A refund can even exceed the grant if an input object releases private credits. Lean proves equivalence to checking the two gates in order, preservation of the resulting balance, and associativity of composition. The same calculation serves ordinary sequencing, independent components and the pool ledger.

**Symbolic demand.** [Demand](../V/LinearEffect.lean) pairs a peak with an upper bound on what remains unavailable at return. Time uses grant and net debit. Storage uses peak extra cells and growth. For a sequence, evaluate the second demand at the original capacity plus the first growth bound. Then compose both resources with one rule.

```text
peak     = max(first.peak, first.residual + second.peak)
residual = first.residual + second.residual
```

The residual is nonnegative. Exact accounting can give back more than a call took. Symbolic composition can safely ignore that additional release, losing some precision. The proof of [effect composition](../V/LinearEffect.lean) connects the two calculations.

**Inference.** A [flow](../V/LinearFlow.lean) is a list of alternatives. Each carries an effect, word and capacity facts, and a [transformation of observed tags](../V/LinearPath.lean). The observations form a tree of sum tags, product nodes, marked buffer leaves and holes for unknown subtrees. Several alternatives can reach the same tag, for example by growing a buffer in different ways.

- A wrap adds a tag. A match tests and removes one. A known disagreement eliminates that composition.
- [Focus](../V/LinearPair.lean) transforms one component and preserves the other. [Side matching](../V/LinearDistribute.lean) pulls a selected tag outside the pair while retaining its nested payload and the sibling.
- [Reordering](../V/LinearReorder.lean) compiles each projection on values together with its projection on observations. An opaque owner moves as a unit.
- The [paired price](../V/LinearTogether.lean) combines alternatives from independent components before comparing its estimate to the sequential one. Both executions use the same order and gates. [Lean verifies](../V/PairEquivalence.lean) that even the first gate error is unchanged.

For every returned receipt, `Flow.Covers` requires a witness among the alternatives. For any compatible partial observation of the actual input, that path must produce an observation compatible with the actual output. This justifies both restricting a public price to a tag and [specializing frame admission](../V/LinearTransfer.lean) to the concrete input tree. Private constructor names remain hidden from callers.

## Free cells needed for progress

A peak bounds extra cells used by a successful execution. A [progress allowance](Modularity.md#what-the-compiler-proves) guarantees an execution can return a receipt when its other costs are funded. For example, a reservation can have a large peak and still return a charged refusal in a full pool. A mandatory `save` needs one free cell. Taking a saved word releases one cell before the continuation runs. The checker subtracts up to one from the constant term of the continuation's allowance using the [same rule as for peak and growth](../V/LinearSaved.lean).

For a sequence let `r` and `t` be the two allowances and `g` the first operation's upper bound on surviving growth. [Lean proves](../V/LinearResponsive.lean) the following rule for the actual intermediate owner. All formulas also take the word arguments.

```text
if t is identically zero    use r
otherwise                   join(r, g + t.after(g))
```

Here `t.after(g)` evaluates the second allowance at the initial capacity plus `g`. The coefficientwise join covers both alternatives, sometimes with slack. When the second operation can always respond, the first can consume every remaining cell. Otherwise even a fallible operation may succeed and leave a later save short. Branches join the allowances of both arms. Operations on a pair run in order, leaving the untouched sibling in place. The allowance for one component can safely use the whole pair's footprint.

A [scratch scope](../V/LinearScopeProgress.lean) illustrates why the checker gives a sufficient threshold. In the [regression](../tests/saved_words.py) the success arm saves and takes a temporary word, and the refusal arm does nothing.

| Free pool cells | Outcome |
| ---: | --- |
| 0 | The scratch header is refused. The call returns after two steps including dispatch. |
| 1 | The header fits. The mandatory save fails. |
| 2 or more | The header and save both fit. The call spends seven steps and releases both cells. |

With zero requirements on both arms the scratch allowance is zero. Otherwise the checker funds the header and success arm, which excludes the refusal path. An allowance below the threshold never causes a blanket rejection.

## Spare capacity and retention

The same [observation tree](../V/LinearPath.lean) moves both a retention mark and a lower bound on spare slots through a product. They answer different questions. The mark bounds aggregate storage that survives a scope. Spare slots say how many words fit without another allocation on one particular owner.

A successful [reservation](../V/LinearReserve.lean) can replace a buffer. Its observation records the guaranteed width and discards the old retention mark. Cancellation preserves the width, while filling consumes it. This explains why a newly enlarged array can support a retry even when it would be unsound to certify zero growth for the original call. Fixed-length loans and indexed patches preserve both capacity and initialized length, so they carry both facts forward.

Refusal returns the original array. Its path adds the refusal tag around the entire incoming observation, preserving both the retention mark and any lower bound on the same owner's spare capacity. The [contract regression](../tests/measures.py) publishes `on refused spare >= input.spare;` and carries it through a call on the first of two owners. A separate execution requests two slots with one spare and no unallocated cells. The request costs steps and fails. A one-slot retry succeeds in place.

For a subsequent reservation, in-place success has its own price and a zero peak. A growing success or a refusal requires insufficient spare capacity. The path transformer discards those alternatives when a known lower bound covers the largest possible request. An unknown word ranges from zero to the largest word. Two uses of the same parameter can be compared without knowing the number. If path compaction loses the observation, the checker keeps the more expensive alternatives. Each published [postcondition](Ownership.md#spare-capacity-on-a-public-exit) is checked across all surviving paths to that exit.

## How a bound crosses a call

The [interval model](../V/LinearInterval.lean) gives each immutable argument a lower and an upper endpoint. Each endpoint is a number or a caller parameter. An exact argument such as `width` has `width` at both ends. This lets a caller compare an established minimum with the maximum needed by a subsequent action even if both refer to an unknown value.

| Use of a local `n` | Endpoint needed | Reason |
| --- | --- | --- |
| Price work depending on `n` | Upper | The cost model is monotone. |
| Infer an outer fact from `n > 0` or refusal | Upper | A larger request is still positive or too large under the same allowance. |
| Infer an outer fact from `n == 0` or an accepted request | Lower | A smaller nonnegative value is also zero or also fits. |
| Publish unused capacity after reserving and cancelling `n` | Lower | Only an amount known to have been secured can be promised. |
| Rule out growth and refusal on a retry | Upper | The request must fit even at its maximum. |

The proof of a [path](../V/LinearPath.lean) quantifies over every caller context containing the actual arguments. A call substitutes the actual operands into that context. A local binding introduces a new interval at position zero and shifts references to earlier arguments. The ordinary identity context recovers the check for one concrete argument vector. Unknown contexts are used when compacting long paths. Prices use the existing affine and quadratic forms. These richer expressions are useful for upper estimates and do not by themselves justify lower guarantees.

[The frame regression](../tests/local_words.py) uses no allocation. A function calls a helper only when its local word is zero. At `k == 1`, the locals `k`, `min(k, k)` and `k / 1` all justify a single frame. With `min(k, len(self) / 2)`, a singleton array takes the zero branch and needs two frames. The checker rejects the one-frame claim.

## Closing an immutable binding

The [word binder](../V/LinearBind.lean) extends the immutable argument vector for the rest of the block. A zero test tags the same owner on either side and then uses the ordinary sum branch. This lets the checker discard impossible alternatives before the local goes out of scope. Fixed expression costs, tag operations and dispatch all use the same [prefix charge](../V/Linear.lean).

Suppose `count = min(k, len(first) / 2)`. At scope exit the checker substitutes `k` for `count` in prices. Pointwise monotonicity of the nonnegative affine and quadratic terms justifies the substitution, including under a maximum. Logical conditions have a direction. A positive count implies a positive limit, and refusal at the smaller request implies refusal at the larger one given the same room. A zero count says nothing about whether the limit is zero. A fitting count says nothing about whether the limit fits. The checker drops those last two facts about the local and keeps exact facts about the outer arguments. Thus the [preview](../examples/library/preview.vlib) can certify one frame when the limit is zero and still return `Empty` for a singleton with a positive limit.

A [fixed loan](../V/LinearLoan.lean) returns a typed scalar result alongside the receipt for the edited buffer. Both forms of `borrow` use this one evaluation. The `into` form passes the receipt to the [ordinary sequencing rule](../V/Linear.lean) and binds the word for one step. The theorem `borrowFixedInto_run` relates this implementation to the original loan followed by a binding of the actual result, including gate failures.

A [growing array loan](../V/LinearArrayLoan.lean) or [preallocated stream loan](../V/LinearStreamLoan.lean) chooses between returning the bare owner and carrying a scalar on the successful exit. The choice preserves cells, held credits, tags and room. [`deliverWord_receipt`](../V/LinearDelivery.lean) connects the result and the returned array to the same helper execution. The two internal alternatives are a value with an owner, or just the unchanged owner. Neither adds an owned cell. [Projection](../V/LinearDeliveryFocus.lean) uses the same framing and distribution rules as a side match to restore siblings on both exits.

The fixed and fallible forms share `receive` and the ordinary sequencing proof. A fixed call can go straight to the binder. A growing call branches first, so only the success arm pays to bind. Sequencing uses the possible retained growth before budgeting later mandatory requests. The result lives in the continuation's frame. Forwarding a bare loan to another caller would require an explicit storage choice to retain that value.

[The common receipt](../V/FallibleLoan.lean) takes an actual completion and a function that packs only its success payload. Its input port can be a single array or a pair. `streamLoan_receipt` ties the returned word and both arrays to the same execution and distinguishes the debit usable for sequencing from actual work. [`Capped.portableWord`](../V/NestedSubstitution.lean) proves that two implementations of the same capped contract expose identical flows and meet the same entry allowance. [`PortableAt.handleWord`](../V/LinearDelivery.lean) extends this to the two handlers when their corresponding bodies are portable. Ordinary `PortableAt.seq` composes the two results. Neither proof assumes equal returned words or equal work.

The result can be any word, so its default price ceiling is 4,294,967,295. The [local count checker](../V/LinearCount.lean) proves both candidate ceilings for a minimum when available. If one would collapse to the entire word range at scope exit, it prefers the other. The [scope](../V/LinearChecker.lean) propagates this information through local aliases. The choice affects the price only. When both bounds are informative and incomparable, the checker still uses the first. No claim about the helper’s particular return value is inferred from its body.

[Scratch admission](../V/LinearScratch.lean) preserves the original tag tree under the second component of a pair and projects it back on release. Prices inside the block see one extra cell of input. Peak usage includes the header. The returned leading array frees at least one cell, so the header contributes no residual growth. The compiler then checks the returned components to see whether it can discard the rest of the temporary growth estimate.

## Which cells survive a scratch scope?

A [path](../V/LinearPath.lean) now carries a second invariant. For every compatible input observation, its marked output leaves occupy at most as many cells as its marked inputs. A mark selects a buffer. The actual value supplies its cell count, including the header. A stale number in an observation cannot prove a smaller footprint.

- Mark visible input arrays and leave a hole at each unexamined sum. The fresh scratch array starts unmarked.
- Reordering, tagging, matching and fixed-capacity edits preserve the marked total. On stream success the destination loses its mark because it may have grown. The reader retains its mark. Refusal preserves both.
- When the scope releases the leading array, project the surviving observation. If every live output leaf is marked, the [retention proof](../V/LinearRetention.lean) establishes that the whole output fits within the original input footprint. The checker sets that edge's growth to zero. A hole anywhere on the returned path keeps the prior aggregate bound.

This is an aggregate inequality. It allows buffers to trade places and does not establish array identity, contents or ordering. The rule changes no peak, step gate, refund or execution. It can reduce the price of later work that depends on the input capacity. In the [parcel probe](../tests/parcel_audit.py), a scan after both scratch arrays have been released now adds `8*capacity + 3` to the general grant instead of `32*capacity + 51`. In [job preview](../tests/preview.py), only success retains a growth allowance. The [swap test](../tests/local_words.py) deliberately returns a grown scratch array and releases the old input. Dropping the entire growth bound just because a scope ended would underprice this case.

## Why some rules stay separate

| Similar mechanisms | Reason for the boundary |
| --- | --- |
| A computation, a credit transfer and a cost estimate | Code executes. The transfer accounts for the actual change in the liquid balance. A proven estimate can be consulted any number of times. Treating the estimate as spendable would let clients duplicate funding. |
| Liquid, held and deferred credits | Only a guaranteed refund can fund the next gate. Held credits belong to the returned owner. Extra savings behind a public contract become available at settlement. Letting clients spend those earlier would make admission depend on the private implementation. |
| [Primitive action](../V/Owned.lean) and [compiled code](../V/Linear.lean) | Both return the same kind of receipt. A primitive action runs with a supplied space allowance. Compiled code must also check each entry grant before proceeding and return a proof that the receipt belongs to its inferred flow. Charging only the final receipt would miss an underfunded prefix. |
| [Pool transfer](../V/TransferCore.lean) and [owner receipt](../V/Owned.lean) | Both expose the same liquid transfer. Only the pool can draw, release or burn host credits. An owner has to balance its local resources without a host source or sink. |
| Time and capacity expressions | Both use the same demand rule. Growth stays affine so substituting it into quadratic prices stays within degree two. `Effect.memory_seq` proves that projecting back to an affine form loses no term. |
| Frames, task slots and steps | Sequential calls release frames fully. Nesting adds depth. A pending job holds a slot across operations, even with zero funding. Neither is a spendable step balance. |
| [Register receipts](../V/Receipt.lean) and ownership flow | A register receipt gives exact work as a function of the returned register's zero or positive class. An ownership exit may have multiple upper bounds and different realized costs even for the same result tag. Replacing exact receipts with those bounds would lose the equality used by [the register example](../examples/receipt.v). |
| [Stream loans](../V/LinearStreamLoan.lean), [commits](../V/LinearCommit.lean), [reservations](../V/Linear.lean) and [walks](../V/LinearWalk.lean) | They share the sum and flow machinery. The primitive proofs differ. A stream can copy with the old allocation still live. A commit checks initialized length and preserves the suffix. A reservation can retain funding. A walk must justify progress and cleanup. A single success and refusal formula would erase these distinctions. |
| Word tests and room tests in products | Both sides see the same immutable operands. They own independent buffers. The same request can fit one side and fail on the other. Focus retains zero and positive tests while discarding component-specific room tests. |
| Pool words and immutable locals | They share the scalar evaluator and expression costs. A pool word is a named, mutable, one-cell asset with a checked conversion at execution. A local is a snapshot in a frame. The checker proves its word ceiling before using it in the function price. |
| Direct prefix writes and report loans | Both use the cursor field writer and the same sum machinery. A direct write returns one owner in `patch`. A report loan returns three in `commit` and must account for the scan, dispatch and public contract. |
| Scratch and reservation | A scratch scope releases a leading array before it returns. A reservation can return pending work and its held credits across the call boundary. Both use the receipt and gate rules. |
| Single focus and adjacent disjoint focuses | The general rule knows the whole footprint. Disjoint owners can divide that footprint when both prices are available together. Applying the split discount to two scans of the same owner would undercharge them. |

## Precision limits and checks

The checker keeps up to 16 flow alternatives and up to 16 incomparable peak or grant terms per alternative. Wider flows fall back to a conservative summary. Each fact list also has a limit of 16. When the size of a composed tag transformation exceeds 64, the checker evaluates it once on an unknown owner with the full word range for each parameter and retains that output. It can then lose an input correlation or a symbolic lower bound. This keeps repeatedly doubled call graphs from expanding during tag analysis. These limits affect inference, never the runtime owners or their balances.

Each spare observation has a single lower endpoint. For example, trimming one word guarantees at least one spare slot and preserves any prior symbolic minimum. The [trim rule](../V/LinearTrim.lean) adds literal counts exactly, but can lose that symbolic minimum when it records the literal gain. A proof of `on ok spare >= input.spare;` can therefore fail even though the array has more room. Recording both bounds would require a rule for incomparable minima.

[Product regressions](../tests/focus.py) cover mixed sibling outcomes, a nested tag moved by a permutation, a zero argument and the one-frame versus two-frame dispatch boundary. [Flow tests](../Workloads/Flow.lean) exercise repeated composition. [Audit tests](../tests/audit.py) compare both providers and all four exits. [Forecast tests](../tests/ranked.py) check that keeping alternative growth policies separate reduces the mixed price coefficient and leaves the execution trace intact.
