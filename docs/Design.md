# A call transfers a machine state

V asks what a caller must know to hand over control safely. Start with an instruction. Give it one register and a balance of steps. Its contract says when it can finish, how it changes the register, and how much of the balance comes back. Use exactly the same contract for a whole function. An instruction is then the smallest implementation whose specification we trust or prove.

This document distinguishes the implemented experiment from the proposed language. [The README](../README.md) has runnable examples. [Research notes](Research.md) explain the choice of proof techniques and the next experiments.

## Two levels of execution

The function machine below proves register behavior, steps and frames. The [resource pool](Resources.md) owns persistent queues and pending jobs. Its checker tracks cells, slots, host transfers, stored credits and cleanup across operations. Dispatch connects the two levels by reserving the checked function’s entry price and frame requirement, then returning unused credits after execution.

## What crosses the function boundary

The machine has an immutable natural parameter `n`, a mutable natural register `x`, natural fuel `k`, and a limit on simultaneous call frames. A successful action returns a pair of register and remaining fuel. Failure is `none`. The language has no operation for reading the balance, duplicating it, or catching exhaustion. This matters for reasoning about extra fuel.

For a fixed `n`, [Action.Exact](../V/Machine.lean) relates an action to its cost `w` and register transformer `f`.

```text
run(x, k) = some(f(x), k − w(x))    when k ≥ w(x)
run(x, k) = none                    when k < w(x)
```

This equation assumes sufficient frame capacity. The interpreter charges one tick at a time. A tick applies its state change only if it can pay. The accounting function `Code.work` and the unmetered register function `Code.effect` are independent structural definitions. `Code.run_exact` proves the equation for every resolved program, input, and initial balance. Termination here also follows from finite syntax, acyclic linkage, and bounded repetition. A future language with arbitrary recursion would need an argument that rules out infinite zero-cost execution.

### Composition and local reasoning

Define `{P} a {Q}` to mean that for every owned state satisfying `P(x,k)` and every reserve `r`, executing `a(x,k+r)` succeeds with some `(y,l+r)` satisfying `Q(y,l)`. This lets the physical call transfer all fuel while the caller's proof keeps a reserve. In the current language the machine equation also proves that additional fuel cannot change a successful result.

[Triple](../V/Hoare.lean) has rules for a tick, an empty action, sequencing, a call, a charged branch, an indexed loop invariant, consequence, and framing extra credits. For instance, write `P * $1` for `P` with one extra credit.

```text
{P}  a  {Q}       {Q}  b  {R}        {P}  body  {Q}
─────────────────────────────        ───────────────────────
       {P}  a ; b  {R}               {P * $1}  call body  {Q}
```

A loop pays once for setup, then once before each iteration. [Examples.addN](../V/Examples.lean) proves that repeating a call to increment sends `x` to `x+n` with exactly `1+3*n` credits. After setup and `i` iterations, the register is `x+i` and the owned balance is `3*(n-i)`. The proof composes the rules without unfolding the interpreter.

## What inference promises

Each [Summary](../V/Summary.lean) carries code, two entry prices, a precision flag, a frame limit, an inferred postcondition and an optional result-dependent price. Lean proofs bind these fields to the same code. A call links the executable body and composes the summary without analyzing that body again.

### Three places to test zero

| Form | Register being tested | Meaning |
| --- | --- | --- |
| `steps at_most ifzero(Z, P)` | Entry | Reserve Z for zero and P for positive |
| `ifzero { ... } else { ... }` | Current | Pay one step, then run the selected arm |
| `spent ifzero(Z, P)` | Return | The exact debit was Z for zero and P for positive |

The two contract tests are logical observations and have no execution charge. A plain polynomial in a step contract assigns the same price to both entry classes. All prices may depend on `n`.

[Cases.lean](../V/Cases.lean) partitions the inputs into zero and positive. For each class the checker tracks whether the returned register must be zero, must be positive, or could be either. Increment guarantees positive. Saturating decrement preserves zero, but positive inputs 1 and 2 give different output classes. An unknown intermediate class forces a conservative coefficientwise maximum of the two downstream polynomials unless a stronger proof applies. When the two polynomials agree the analysis can retain exactness. These output facts form part of the Lean summary used by callers. The CLI prints them after the step, frame and receipt fields, even for an opaque cost declaration. They are inferred afresh at each build and currently have no surface annotation to pin them across library versions.

### Work and capacity

| Form | Work at execution | Additional frames reserved by inference |
| --- | --- | --- |
| Empty body | 0 | 0 |
| Increment or decrement | 1 | 0 |
| Sequence A then B | Work of A plus work of B at A's result | Maximum of both limits |
| Call A | 1 plus work of A | 1 plus the exported limit of A |
| Repeat A | 1 plus the sum of 1 and the current body cost at each iteration | Limit of A |
| Zero test | 1 plus work of the selected arm | Maximum of both limits |

Only a call reserves a frame. Direct entry uses zero frames. Every return restores its slot, so subsequent calls and loop iterations can reuse it. The static bound considers both arms and the loop body even at zero iterations. A declared `frames K` is checked and published, allowing a callee to keep spare capacity in its interface. [Stack.lean](../V/Stack.lean) enforces the actual limit locally. `Code.runStack_eq` proves sufficiency of the structural bound and `Code.runStack_success` proves that any successful run agrees with the fuel-only interpreter, including runs below the bound.

In a loop the runtime evaluates the work function at each new register. The checker uses an inductive invariant for each entry class. If the body preserves that class, every iteration can use its price. Otherwise the invariant admits both classes. [The conditional example](../examples/conditional.v) needs at most `1+3*n` steps from zero and `1+2*n` from positive. From zero the first increment can change the costs of all later iterations. The global precision flag is conservative whenever even one entry class loses exactness.

### Exact spending and refunds

- `infer` exports the synthesized budget and any derived receipt. Normalizing at each declaration keeps repeated calls from duplicating ever larger expressions.
- `exact C` requires a precise entry price equal to C in both classes.
- `at_most C` checks the upper bound and hides exact spending unless a separate `spent` clause requests it. The interpreter always returns unused fuel.

A [Receipt](../V/Receipt.lean) proves `work(n,x) = receipt(n,effect(n,x))`. Its balance theorem gives `fuel left + receipt(n,result) = initial fuel` for every successful execution. Fixed costs, exact prices for class-preserving operations, prepending a fixed charge, and calls are supported derivations. An assertion the checker cannot derive fails. For example, `ifzero { inc; } else {}` can return 1 after either one or two steps. A zero-versus-positive receipt would be unsound.

[The receipt example](../examples/receipt.v) shows why a caller cares. In `balance` the first component is a call and the second is a branch. Each tests the same intermediate value in its specification.

| Intermediate result | Call including dispatch | Continuation including test | Total |
| --- | ---: | ---: | ---: |
| Zero | 3 | 3 | 6 |
| Positive | 5 | 1 | 6 |

Adding independent maxima would reserve eight. `Summary.seq` keeps exact forward prices. Otherwise it adds the receipt to the continuation price separately for each intermediate class, then applies the prefix postcondition to restrict the reachable totals for each entry. Equal reachable totals and an exact continuation recover exact spending. For an upper bound, the checker takes a coefficientwise maximum across reachable alternatives and uses the result when it fits the existing forward estimate.

In `unequal`, the zero branch costs two and the positive branch costs one. The corresponding totals are five and six. Zero entry can reach only the first total. Positive entry can reach either. This yields `at_most ifzero(5, 6)`. A declaration of `exact 6` fails. This proof establishes a use for returned fuel without exposing a fuel-reading instruction.

## Searching for a bound proof

An optimizer can contribute either a better implementation or a better estimate for an existing implementation. The first needs an equivalence proof and a resource bound. The second needs evidence that the same execution fits the new estimate. The checker accepts a candidate only when it can establish the requested contract. Search order, heuristics and time limits can change which proofs are found.

[BoundSearch](../V/BoundSearch.lean) checks a proposal for proving `A(n) ≤ B(n)` for every natural size. A candidate supplies a cut point `k`. The verifier checks every size below `k`, substitutes `n = m + k` in both polynomials and compares the resulting coefficients. [Polynomial normalization](../V/Polynomial.lean) preserves evaluation. The shifted comparison therefore covers every remaining size. For example, `n ≤ n*n` holds at zero. Above zero the obligation becomes `m + 1 ≤ m*m + 2*m + 1`, which follows coefficient by coefficient.

The default proposals are 0, 1, 2, 4 and 8. Each successful `Cost.Certificate` carries the cut and the universal inequality. A solver can supply other candidates to `Cost.verifyCut` without extending the trusted rules. The tests use 10 to prove `20*n + 1 ≤ n*n + 101`, which the default search misses. The finite check matters too. For `4*n ≤ n*n + 3`, a shift of four certifies the tail while the inequality fails at two. Diagnostics report a size where the **estimate** exceeds the request when one is found. An inconclusive search leaves the obligation unresolved. A conservative estimate can exceed a limit even when the actual implementation fits.

[ArrayRoutine](../V/ArrayRoutine.lean) tries two ways of pricing a loop that always returns on the first visit. A uniform constant can be better for long inputs and worse at zero. The ordinary loop rule remains available to prove an explicit length-dependent budget. Both derivations use the same statement compiler and evaluator. Callers continue to pay the published contract.

An unproved inequality can also be discharged by hand in Lean. [Examples.quadraticBudget](../V/Examples.lean) gives a manual derivation of a bound now proved automatically with a cut of one. The surface syntax has no proof hints yet.

## How far the proof reaches

1. `inferCmd` returns a proof of `Resolves` relating every parsed command to executable code in an environment. In particular, every call refers to the body returned by the name lookup.
2. `checkDecl` proves freshness, name agreement, resolution, and contract agreement. `check_sound` combines a derivation for the declaration list in source order with a total resource triple for each returned entry.
3. `Summary.stackTriple` combines the step guarantee with the frame cap and register postcondition. `Summary.guarantee` says the resulting fuel equals the reserve plus the slack, where slack plus actual work equals the advertised bound. For an exact signature the slack is zero. `Code.run_exact` covers the underfunded case too.
4. [Backend.lower](../V/Lowering.lean) returns a target summary with a proof of equality of register transformers. `Backend.compile` then checks a separate target contract. `Backend.compile_sound` gives the source result and target accounting on success.

The proofs start at Lean syntax trees. The hand-written parser, source rendering, command-line plumbing, Lean's native compiler, operating system and physical hardware are outside the proof. No user-defined functional postcondition is parsed yet. Functional specifications such as `addN` live in Lean. Steps count abstract events only. In particular, arbitrary-precision arithmetic, stack usage and the work of the verifier have no physical cost guarantee.

## Inferring costs back from a target

Treat a source contract, a choice of lowering, and a target contract as three separate inputs. This avoids silently changing what an exact source promise means when an optimizer removes work.

```text
source tree  ──source checking──▶  resolved body + source summary
                                          │
                                 choose implementations
                                          ▼
                              target body + effect proof
                                          │
                             compose target summaries
                                          ▼
                              inferred target polynomial
                                          │
                           check requested target budget
```

In the prototype both languages use the same abstract machine. The backend can replace a primitive by any certified implementation with the same register transformer. It can retain a call or substitute its body. The example backend in [V/Examples.lean](../V/Examples.lean) implements a primitive indirectly. The two CLI backends differ only in call dispatch.

For `nested` there are `n*n` calls. Keeping them costs `3*n*n + 2*n + 1`. Inlining costs `2*n*n + 2*n + 1`. The target budget can therefore rule out a correct translation. At `n = 2` the witness is 17 steps versus 13. The CLI shows both prices without modifying the original signature. `run` executes the source machine.

Source checking respects opaque interfaces. The pricing experiment has the entire resolved implementation, so it may infer a tighter target price even for a source function declared `at_most`. This price is specific to the linked bodies. [The CLI pricing pass](../V/Sharing.lean) maintains aligned source and target environments. The source is checked once. Each declaration is lowered once per candidate. A call reuses its callee’s target summary and shared code, including in inline mode. The target proof uses the source resolution derivation to justify the lookup. `PricedEntry.guarantee` connects the source result to target execution under the target fuel and frame limits, including any result receipt. The regression suite prices a chain of 40 doublings in both modes. Name lookup is still linear in the number of earlier declarations. The standalone `Backend.lower` API on anonymous code can still traverse the entire expanded tree.

[Sharing.search](../V/Sharing.lean) accepts an ordered list of backends. The CLI's `price auto` tries direct calls first and then inlining. Its `CertifiedPrice` retains both the inferred price and the certified target with proofs of register equivalence, the requested contract and the frame limit. A target can be cheaper than the caller's budget. The selected mode is the first that fits. Failure says only that none of the tried candidates was certified.

A next step is to have each instruction implementation expose an event vector. For the nested program, keeping calls gives `n²` increments, `n²` dispatches, `1+n` loop setups, and `n+n²` iteration ticks. Pair those counts with a target price vector to obtain a parametric polynomial. This works for independent additive prices. A stateful target such as a cache needs a transition specification or conservative bounds. For each fixed target, verify the resulting annotation against the lowered program. Preserve both the inferred expression and the reason for any failed budget check.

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
