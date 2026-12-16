# How V checks a library

Start with a call such as `call pick(dst, src) else { ... };`. What can the callee change? How much must the caller supply before the first read? What remains available to the next operation if the call succeeds or refuses? V answers those questions at a function boundary. A client can review a published contract without redoing the provider's analysis.

The [language reference](Language.md) covers syntax and the [verification guide](Verification.md) identifies each theorem's assumptions. The [register machine](RegisterMachine.md) is a separate experiment in exact spending and target prices. Pools can still dispatch register jobs.

## Three kinds of library function

| Function | Access | Evidence a caller can use |
| --- | --- | --- |
| Word | Immutable 32-bit arguments and a private frame | Work bound, optional result ceiling and optional exact formula. The checked result also holds in a source interpreter. |
| Array | One exclusive destination, optional shared readers and word arguments | Step and frame bounds, and the permitted length, capacity and exit behavior of this operation. The caller retains the handles. |
| Owning | A consumed product or tagged sum, plus word arguments | The type of each returned owner, bounds on grant, debit, extra cells and frames, and any published progress or exit guarantees. |

The [linker](../V/Library.lean) checks each imported unit against its visible declarations before flattening the program. Array calls in a pool use the visible signature to separate reader handles from scalar expressions. A reader can occur twice. Passing the destination as a reader would let a write change a subsequent read, so the linker rejects it. An owning call instead consumes a binding pattern and installs a new one.

## One loop from source to receipt

```v
fn pick(mut array dst, array src) steps infer {
  for x in src {
    if x % 2 == 0 { emit dst x; }
  }
}
```

The [array checker](../V/ArrayChecker.lean) resolves the loop item and checks each arm. The [resolved block](../V/StreamBlock.lean) contains assignment, emission, sequence, branch and the empty operation. Lowering gives each block an executable step, a preview, and proofs that bound its growth, peak and work. Sequencing adds the bounds. A branch adds the guard and takes the larger arm bound. The run pays for the chosen arm. The continuation occurs once, outside the arms.

The test reads three operands, computes remainder and equality, then transfers control. That costs six ticks in each pass. Emitting a single variable adds at most seven across both passes after charging the change in buffer potential. Two advances give a visit rate of `2 + 12 + 7 = 21`. The signature uses `21*n + 4`, where `n` includes both entry lengths. A direct call can use the separate lengths and destination capacity.

With an empty destination and input `[1, 2, 4]` stored in four slots, the two final arrays occupy eight cells including their headers. The old destination stays live during the second append, so the peak is nine. The [receipt test](../tests/core_language.py) checks both sides of that boundary. Pool dispatch adds one tick outside the table.

| Pool cells | Exit | Reserved | Spent | Returned | Destination |
| ---: | --- | ---: | ---: | ---: | --- |
| 8 | `full` | 67 | 28 | 39 | `[]` |
| 9 | `ok` | 67 | 56 | 11 | `[2, 4]` |

At eight cells the forecast refuses before writing. A short report destination on a cursor commit has its own `short` exit. Both refusals select the pool fallback.

[Block.scan_adequate and Block.forecast_adequate](../V/StreamBlock.lean) compare both passes with a fold over plain arrays and counters. The model computes capacity growth, temporary overlap and the two charges independently. It shares the resolved word evaluators. Other array forms, including indexed edits and cursor merging, still have their own lowering and evidence.

## Grants, refunds and owner layout

A caller must fund the next gate before consuming its refund. If the first step needs `a` and guarantees `b` back, a continuation that needs `c` raises the initial request to `a + max(0, c - b)`. A saving discovered during execution is available at settlement. It cannot retroactively admit the continuation. [Credit](../V/Credit.lean) proves the composition rule. [Resource flow](ResourceFlow.md) works through actual calls.

The [ownership checker](../V/LinearChecker.lean) keeps distinct effects for possible input and output paths. Composition carries forward the possible increase in capacity and the remaining liquid cost. For [repeated reservations](Ownership.md#funding-repeated-reservations), an additional proof tracks logical length and potential across linked calls and [explicit amortized contracts](Modularity.md#repeating-a-call-through-a-contract). It can tighten individual bounds without changing execution. Scratch and live storage can overlap. [Ownership](Ownership.md) explains why a maximum extra allocation can exceed the final growth, why unfinished work can own credits, and when labels survive a call. The checker limits the width of the path relation. It also rejects inferred coefficients beyond its representation budget before publishing or reusing them.

## What a pool establishes

A pool describes a closed scenario with specific inputs, grants, cells, slots and frames. Linking checks declarations and call signatures even in skipped code. Preflight follows the selected path, including actual refusal decisions. A successful check establishes closure and accounting for this linked scenario. Changing one input or substituting a provider with a different data result can change the path. Recheck the scenario. [Provider comparison](Verification.md#audit-one-replacement) and [portable clients](CoreLanguage.md#independent-meanings-for-owners-and-pools) address different questions.

## Proof boundaries

[Core.Code](../V/Core.lean) connects a typed pure program to its evaluator. Word functions and some array operations use it. Stream steps also need a dry run and an allocation model. Owning operations need exclusive inputs, possible exits and private credit. The production checker still has distinct representations for these obligations. The [core language study](CoreLanguage.md) describes which rules can be shared and what evidence a replacement must preserve.

V counts operations of an abstract machine. A result such as 56 steps makes a prediction about that machine. It provides no latency or memory-in-bytes guarantee for a host executable.

## Searching for a bound proof

An optimizer can contribute either a better implementation or a better estimate for an existing implementation. The first needs an equivalence proof and a resource bound. The second needs evidence that the same execution fits the new estimate. The checker accepts a candidate only when it can establish the requested contract. Search order, heuristics and time limits can change which proofs are found.

[BoundSearch](../V/BoundSearch.lean) checks a proposal for proving `A(n) ≤ B(n)` for every natural size. A candidate supplies a cut point `k`. The verifier checks every size below `k`, substitutes `n = m + k` in both polynomials and compares the resulting coefficients. [Polynomial normalization](../V/Polynomial.lean) preserves evaluation. The shifted comparison therefore covers every remaining size. For example, `n ≤ n*n` holds at zero. Above zero the obligation becomes `m + 1 ≤ m*m + 2*m + 1`, which follows coefficient by coefficient.

The default proposals are 0, 1, 2, 4 and 8. Each successful `Cost.Certificate` carries the cut and the universal inequality. A solver can supply other candidates to `Cost.verifyCut` without extending the trusted rules. The tests use 10 to prove `20*n + 1 ≤ n*n + 101`, which the default search misses. The finite check matters too. For `4*n ≤ n*n + 3`, a shift of four certifies the tail while the inequality fails at two. Diagnostics report a size where the **estimate** exceeds the request when one is found. An inconclusive search leaves the obligation unresolved. A conservative estimate can exceed a limit even when the actual implementation fits.

[ArrayRoutine](../V/ArrayRoutine.lean) tries two ways of pricing a loop that always returns on the first visit. A uniform constant can be better for long inputs and worse at zero. The ordinary loop rule remains available to prove an explicit length-dependent budget. Both derivations use the same statement compiler and evaluator. Callers continue to pay the published contract.

An unproved inequality can also be discharged by hand in Lean. [Examples.quadraticBudget](../V/Examples.lean) gives a manual derivation of a bound now proved automatically with a cut of one. The surface syntax has no proof hints yet.

## Pricing array libraries

[ArrayPricing.search](../V/ArrayPricing.lean) first links the source and checks its declarations. The direct candidate uses each published bound and one frame for each active function, including entry. The inline candidate reuses the [statement compiler](../V/ArrayChecker.lean) with nested dispatch charges and nested frame increments set to zero. It infers costs from the linked bodies, including callees with deliberately padded public contracts. Source preflight remains independent of target search.

For an array target with a step limit, `auto` can perform another topological pass using the all-visits rule when the default pass fails and the frame limit fits. In direct mode, this pass reuses checked explicit contracts. The selected bounds propagate into callers. The search considers one uniform loop rule per pass. It does not enumerate mixtures for individual loops. The proof choice travels with the reported price. The default derivations use `direct` and `inline`. Pass `direct-all` or `inline-all` to either `price` or `quote` to reproduce the all-visits derivation on the same source.

The [journal wrapper](../examples/library/continued.vlib) has a direct price of `5*n*n + 6*n + 31` with four frames. An inline target fits `11*n + 28` with one frame. The change of degree comes from inspecting the linear checksum behind its quadratic interface. Removing the three nested dispatches accounts for three steps on the successful path. The refusal path reaches only two dispatches.

Each candidate contains executable routines with Lean proofs of their resource bounds. `CertifiedPrice` verifies the requested polynomial for all lengths and the frame cap. The array compiler keeps argument evaluation, writes, refusal and result delivery in the same order in both modes. [Differential tests](../Workloads.lean) compare results, owner data, capacity, temporary space, work and frames. A general equivalence theorem relating the two array derivations is still open. Any future transformation moving a reservation across a write would need to prove preservation of the failure state as well as the successful output.

## Binary partition search

[Partition.lean](../V/Partition.lean) maintains a half-open interval inside the initialized words. A midpoint probe discards at least half of the current interval. A true predicate moves the lower endpoint above the midpoint. A false predicate moves the upper endpoint down to the midpoint. Lean proves that every probe has a valid index and that the result is at most the length. The number of probes is at most `bits(n) = floor(log2(n)) + 1` for positive `n`. At zero the bound is one and execution makes no probes.

The functional theorem assumes that a cut exists with the predicate true exactly below it. The result then equals that cut. V does not prove sortedness of an input. Safety and resource bounds hold for a nonmonotone predicate too, but the returned position need not be the first false value. The destination is a 32-bit word, so an index outside its range wraps. The [trial domain](../trials/01-bisect/task/spec.md) excludes such lengths.

A search pays two steps for setup and assignment, plus one probe step and the cost of the predicate for every midpoint examined. In the [search library](../examples/library/search.vlib), the comparison reads two words and costs one more tick. A local initializer and the return cost two steps each. Together these give `4*bits(n) + 6`.

[The cost algebra](../V/Polynomial.lean) groups products of bit-length factors by the sorted list of their offsets. Each coefficient is an ordinary polynomial in `n`. Lean checks that every list is sorted and that its cached degree equals its length. Multiplication merges the two lists, keeping duplicate factors. When one operand has a single list of offsets, every key acquires the same additional factors. Distinct keys stay distinct, so this case needs no search for matching keys. This matters for [deeply nested repeats](../tests/nested_visits.py), where each new level multiplies by one more `bits(n)`.

A shift by `k` changes `bits(n + j)` into `bits(n + k + j)`. This keeps the existing finite-prefix proof sound. The solver can also bound a bit length by its argument plus one when proving a looser polynomial budget. It can miss valid inequalities between distinct logarithmic terms.
