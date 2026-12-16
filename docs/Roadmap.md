# V roadmap

> This roadmap records the original checker and its experiments. The
> [current research goal](../greenfield/Goal.md) carries the five commitments
> forward to V2. The root build still runs the original checker.

**Goal.** A library author can publish a checked resource contract once. An unfamiliar client can use it without reading the implementation, and a compiler can choose a cheaper implementation while preserving its promises. Keep routine reasoning automatic. Spend annotations on the invariants that determine whether the algorithm fits.

**Research focus.** AI authors write the programs, proofs and tests. Human reviewers should be able to work through an example, inspect the assumptions and reproduce a failure. The main question is whether an AI author can predict how [resource contracts compose](Modularity.md#composing-a-funded-caller) using the public rules. Production deployment, release engineering and human authoring studies are outside the current goals.

## Review status

| Concern | What the repository now checks | Remaining limit |
| --- | --- | --- |
| Composition | [Shared control](../V/PathControl.lean) and the [typed core](../V/Core.lean) support word programs. [Counted loops](Language.md#counted-visits) compose with branches, fixed calls, other counted loops and ordinary bounded visits. [Counted scan relinking](Verification.md#relink-a-sequence-of-scans) composes through branches, calls, append and allocation failure. [Named slots](Ownership.md#named-owner-slots) resolve to checked paths through nested owner pairs. | Several stream and multi-input forms still have separate compilers. Product shapes and public proof paths remain positional. |
| Independent semantics | [Resolved word declarations](Verification.md#from-a-word-declaration-to-an-execution) and [straight-line counted array bodies](Verification.md#compare-the-compiler-with-linked-source) agree with source evaluators on actual work and results. An [independent interpreter](Verification.md#meter-owner-and-pool-operations-independently) exercises owner reservations and pool ledgers. | The interpreter covers a subset. General source adequacy for owners, pools, other traversals, parsing and native execution remains open. |
| Data across replacements | Exact word formulas reach [owning continuations](Verification.md#from-a-fixed-scan-to-an-owner) under a shared allowance. [Closed runs](Modularity.md#compare-two-closed-executions) can be checked event by event. | Ordinary resource contracts permit different data. A proof about one owner call does not fund subsequent pool operations automatically. |
| Evaluation | [Archive replay and development controls](Evaluation.md#archived-trials) are separate. The [freeze tool](../tests/freeze_trial.py) checks a retained binary even after the source changes. | A prospective [replication](Evaluation.md#replication-design) needs independent samples, external timestamps and withheld mutants. Missing historical binaries cannot be recovered from hashes. |
| Test coverage | [CI](../.github/workflows/check.yml) audits the full imported library and CLI, checks standalone Lean studies, replays the archive and runs the RV32 experiment. Randomized word, counted-path and owner tests share a replay seed. [Every V excerpt](../tests/doc_blocks.py) in the README, guides and examples gets an executable context. | Numeric snapshots remain in older regressions. The target-machine experiments have separate toolchain requirements. |

## Current work

Start with the [short audit](../README.md#audit-the-research). Use the [verification map](Verification.md) to locate the claim under review. For each change, have an AI author predict the exit, data, work and required funding before running the changed checker. A separate scorer should test a boundary and a plausible wrong implementation. Preserve discrepancies, including mistakes in the scorer. Use the [frozen trial protocol](Evaluation.md#before-opening-the-task) for claims about unfamiliar tasks.

| Work | Current evidence | Next check |
| --- | --- | --- |
| Contract composition | [One call and its final drops](Modularity.md#what-the-two-proofs-share) have a common funding argument. [Sample log](Verification.md#check-a-client-with-a-retry) transfers one allowance through a retry on a named exit. | Test a continuation that uses a returned value. Include a case where relying on a private refund would underfund cleanup. |
| Predictable expression costs | The [timer example](Language.md#count-the-evaluations) and [cursor comparisons](../tests/cursor_work.py) count planning, writing and skipped evaluations. | Follow the same calculation into commit fields and partition predicates. Preserve existing capacity and count proofs. |
| Identity and ownership | [Sink keys](Verification.md#follow-two-sink-keys) survive composition and the isolated rerouting policy. A control duplicates a key while meeting the resource bounds. | Extend the argument to the conditional policy and general reordering. Retain the host check. |
| Generality | [Sample drops and link compression](Interactions.md#can-a-helper-perform-the-store) can share a fixed writing helper. The [meter proof](Verification.md#check-the-whole-meter-loop) covers extraction from a loop with a stride, for every buffer and starting word. | Generalize the rule for replacing a checked edit by a helper. Prove that the helper sees the same address and operands, including when the caller changes a word after checking the address. |
| AI evaluation | [Fifteen archived exercises](Evaluation.md#archived-trials) include [queue service](../trials/15-queue-service/REPORT.md), with exact cost predictions on the first attempt. | Test whether another author can budget an unfamiliar continuation from a public contract alone. Retain the first prediction and a faulty provider. |

Keep the [native backend](../experimental/rv32/README.md) as a separate semantics experiment. Its next evidence is a simulation of one complete visit. Source costs and target observations should remain separately reported.

**Precision is best effort.** An upper bound must be sound. It can be loose. Improve inference when a practical client exposes an obstruction. A tighter estimate by itself is insufficient reason for a new construct or a special case.

## 0.1 · One library language

An author publishes a checked array library. Another author can call it in a finite pool, handle refusal, retry and cleanup, then replace the provider while keeping the published resource proof. The experiment succeeds when they can predict what happens across those boundaries and explain a rejection without inspecting the compiler. Syntax and costs can change as we learn.

**0.1 research scope.** Start with the [retry walkthrough](../examples/README.md), then try [checked input edits](Language.md#fixed-edits-with-readers) and [replacement checks](Modularity.md#checking-a-replacement). Two AI authors wrote new libraries, one with a [syntax brief](../trials/11-histogram/REPORT.md) and one using the [public docs and CLI alone](../trials/12-changes/REPORT.md).

| Commitment | What counts as evidence | Status |
| --- | --- | --- |
| 1. Define a coherent language | A single [library reference](Language.md) covers words, arrays, owners, loans, exits, imports, pool calls and resource clauses. Check each interaction across callers. Explain restrictions, fix accidental differences and isolate special cases that have no general rule. | The [interaction audit](Interactions.md) now covers independent buffers and switching writable loans. Single arrays and preallocated batches share success-only word delivery. A public guard can move to the owning caller. Private guard decisions remain inside the helper. |
| 2. Check provider replacement | Pick an interface before testing the candidate. Prove both implementations conform to it. Reject a weakened promise even when the current client would still work. | [Replacement checks](Modularity.md#checking-a-replacement) cover words, uniform fixed edits, selected owning functions with explicit progress and compiled capped aliases. |
| 3. Make failures actionable | Distinguish a charged refusal from an underfunded call and an invalid library promise. Show which operation or declaration failed, where it came from, and how to repair it. | The [walkthrough](../examples/README.md) and [tests](../tests/explore.py) cover these cases. Some errors still point at an entire function or pool. |
| 4. Test the public workflow | Give an independent author a fixed interface and docs. Check the first submission under both providers, including data, charges and cleanup. Record every dependency on hidden details. | [Two-array client](Evaluation.md#writing-a-client-from-the-public-contract) passed on the first attempt within the promised space. A run below it exposed a real difference. The [print queue](../trials/10-print/REPORT.md) exposed a grant proof failure and a word-sized indexing assumption. |
| 5. Make experiments reproducible | Build from the pinned toolchain, replay the suite and archived trials, and publish the assumptions behind each demonstrated result. | [CI](../.github/workflows/check.yml) records the revision, toolchain and executable digest and checks [axiom dependencies of every declaration in V and Main](../tests/Audit.lean). Local [trial snapshots](Evaluation.md) pin experiment inputs. |

Keep the first tour focused on library code. Register programs, terminals, scheduling and optimizer studies remain useful experiments. Higher-order contracts, general recursion, arbitrary stack suspension, physical deadlines and whole-program correctness lie outside this milestone. Keep the [proof boundaries](Review.md#open-proof-obligation) visible when changing the compiler.

## What ordinary library code still needs

The next experiments start with programs that currently fail to compose. Each has a useful intermediate result, a condition for moving on and a case the checker must reject. The first three rows track core implementation. The [layout experiment](../experimental/generic/README.md) tests the fourth before adding syntax.

| Question | Test program | Evidence required |
| --- | --- | --- |
| Can an author extract a calculation? | [Temperature calibration](../examples/library/temperature-offset.v) uses one pure helper in a pool, a scan and an owning update. [Counters](../examples/library/counters.vlib) adds a local. [Guarded word calls](Language.md#returning-early-from-a-word-function) report path-dependent work at metered sites. The [timer example](Language.md#count-the-evaluations) follows one calculation through a stream, batch and flag test. | Keep each operand's evaluation count, check the body once, account for any added calls and preserve hidden dependencies. Reject unbounded counts even when a parameter is unused. |
| Can the same block run in different contexts? | The [filter test](../tests/ordinary_blocks.py) runs in both orders. [Extracting a fixed edit](Interactions.md#can-a-helper-perform-the-store) works inside ordinary bounded visits and checked blocks. | Share the branch and continuation rules. Check data, access order, early exits, peak frames and refunds. Reject an escaped address and a second mutable loan. |
| Can independent buffers participate in one algorithm? | [Matrix multiplication](../examples/library/matrix.vlib) uses two shared inputs. [Partition](../examples/library/split-runs.vlib) switches the writable owner between passes. Next test a client that needs both writes in one visit. | Check nested visit bounds and changing lengths. Permit shared readers. Reject aliased writes. Account for partially completed edits on each exit. Compare to a simple reference implementation. |
| Can a library abstract over data and behavior? | Use the same bounded traversal for words and two-word records, then supply two comparison routines behind one resource contract. | Preserve element layout, call depth and costs across providers. Test a comparator that exceeds the advertised price. Start with fixed layouts and first-order calls before general higher-order values. |
| Can a library define stored computational potential? | Publish a growable array whose successful cheap appends fund later resize copies. Mix appends, refusal, cancellation and transfer between clients. | Prove the sequence bound from the initial balance, charged work and final potential. No double spending. A counterexample must expose any operation that loses the invariant, including a representation change. |
| Can data invariants justify resource promises? | Give a search library a sorted input abstraction and a checked interval invariant. Compare it with [explicitly bounded search](../examples/library/gallop.vlib). | Distinguish exhausting a safe limit from finding the right result. Show what a caller needs to know, how the provider establishes it and how an update can invalidate it. |

Before promoting a general rule, test it in at least two unrelated programs and compare the receipts with their simpler implementations. Use a fresh independent library trial after the first two rows. Keep [compilation research](../experimental/llvm/README.md) separate from these acceptance tests.

## Delivery order

| Milestone | State | Evidence required to finish |
| --- | --- | --- |
| 1. Bound growth across calls | Complete | Both selectors in V use at most `min(k,n)` new slots on a fresh output. Later values can displace earlier ones. A second library uses the same rule. |
| 2. Support efficient indexed algorithms | Complete | A library heap and an unrelated indexed algorithm share checked access and loop rules. Both selectors and both clients meet the [original time and storage requirements](../trials/02-heapq/task/spec.md). |
| 3. Make library guarantees reusable | Complete for capped streams | Two interchangeable library implementations satisfy one interface. Clients retain their proofs under substitution. Move one traversal policy out of compiler-specific code. |
| 4. Test an unseen client | Complete, partial result | A separate implementer attempts a fresh client against a frozen library and checker. Publish the first result, including failures and implementation details the client had to inspect. |
| 4a. Compose client calls | Complete for pools | Meet the parcel task using V alone, with no host-computed pair count, artificial allocation refusal or repeated report scan. Check the same rules on a second client. |
| 5. Compose ownership and suspension | Complete for buffer walks | A library object holds two independent owners. A resumable buffer traversal can be cancelled at every yield. Prove closure and reject double resolution, leaked loans and underfunded cleanup. |
| 6. Call borrowed libraries from an owned function | Complete for the tested loan forms | Package the parcel audit with public success and refusal exits. Prove preservation of unloaned owners and charge simultaneous scratch. Exercise a second library and both selector providers. |
| 7. Separate temporary growth from retained growth | Complete for fully tracked results | Prove zero retained growth for the parcel wrapper, retain actual output growth for job previews and preserve the peak during replacement. Compose two calls and compare the inferred price with the current one. |
| 8. Test another unseen library client | Complete | Freeze the checker and interface. Have an independent author select a task and a separate implementer use the public resource and behavior guarantees. Score the first attempt before changing V. |
| 8a. Define resumable work in a library | Complete for explicit word state | Reimplement a basic walk and the interrupted telemetry transform with the same general operations. Check a second stateful algorithm and preserve constant per-call bounds. |
| 9. Report the funding needed by a pool | Complete for a fixed schedule | Derive peak liquid demand from the existing credit transfer rules. Show the required grant alongside work. Test one-step deficits, multiple draws, held credits and provider substitution. |
| 10. Publish guarantees on individual owners | Complete for literal widths | A retry client uses a public lower bound on spare capacity after abort. Track the owner through reordering and consumption. Reject a guarantee attributed to its sibling. |
| 10a. Preserve a parameter through a ticket | Complete for word endpoints | Pass a caller-supplied width through opaque ticket acquisition, cancellation, permutation and retry. Check both zero and positive widths. Reject a guarantee for an unrelated parameter. |
| 11. Evaluate an unseen owning client | Complete, partial result | Offline intake passed 3/23 cases with each provider. All 22 first stages worked. Neither provider required source inspection. |
| 11a. Remove provisional records in a library | Complete in development | Both providers now pass 49/49 prefixes. Check the same rules on an independent rollback library and a two-channel backfill. |
| 13. Check callers against published evidence | Complete for explicit ownership calls | Both controls now agree under contract calls. The intake library has identical public estimates across providers in both modes of the [modular replay](../trials/07-intake/development/README.md#checking-the-provider-boundary). |
| 13a. Preserve precision at the call boundary | Complete for net debit and growth | Verify both caps on intake and two successive parcel audits. Check the effect of weakening each promise independently. |
| 12. Bound the visits of a conditional scan | Complete for mutable element scans | The loop enforces its visit limit in either direction. The five-ticket grant is independent of prefix size, and a second library certifies two passes using the same rule. |
| 14. Make scope and call structure consistent | Complete for array words and pool calls | Compare local words and grouped fields across scans, guards, helper calls and returns. Check alias rules on skipped branches and allow mixed library declarations. |
| 15. Follow one fallible operation through its callers | Complete for a growing array | Exercise early success, refusal, retry and cleanup through a direct pool call, a borrowed helper and an owning wrapper. Compare exits, surviving owners, charges and refunds under linked and contract calls. Explain each unsupported combination. |
| 16. Test an unfamiliar composition | Complete | The audited reports client passed 18/18 cases with each provider on its first submission. |
| 17. Prove that funding survives provider substitution | Complete for typed compositions | Reuse a caller certificate through nested calls, branches and products. Establish progress at the pool gate and exercise the proof on the trial client. |
| 18. Carry progress proofs through elaboration | Complete for arbitrary free space without mandatory saves | The checker introduced progress proofs on actual bodies and a conservative test for direct and transitive saves. The report test consumes the compiled providers and their proofs. |
| 18a. Publish a property of an opaque owner | Complete for projected amounts | Prove that ordering and cancelling an opaque ticket preserves the requested room across both contract calls. Exercise a second resource source and product permutation. |
| 18b. Test an unseen library with two authors | Complete | Both [stock transfer libraries](../trials/09-stock/REPORT.md) passed all 25 schedules. A separate client checks all three calls through their public resource contracts. |
| 19. Compose mandatory storage requirements | Complete for sufficient entry allowances | Taking a cell funds its replacement. Both resumable libraries can advance at zero free cells. A second unfunded save fails. Fallible operations retain charged refusal. |
| 20. Preserve a storage guarantee across providers | Complete for explicit allowances | A nested client uses one checked progress promise across providers. A replacement that needs more space fails even when it meets every receipt ceiling. |
| 21. Check replacements against a frozen interface | Complete for selected owning functions | Check a candidate against a previously chosen public contract. Detect a missing or weakened promise before rechecking clients. Start with unchanged typed ports and exercise two implementations with different storage needs. |
| 22. Preserve a result through a fallible loan | Complete | A single-array helper returns a word on success to an array function, an owning function or a pool. [Tests](../tests/loan_completion.py) distinguish a successful zero from refusal, preserve siblings and check the storage needed by the next operation. |
| 23. Account for early returns in report loans | Complete for public guards | [An owning library](../examples/library/heartbeat-policy.vlib) uses named exits for skipping, writing and running short. The checker describes a guarded helper as a possible write. Private guards still prevent borrowing it as an unconditional report. |
| 24. Return a word through a stream loan | Complete for preallocated one-reader batches | A [batch](Resources.md#a-final-pass-after-a-batch) can forward a final helper’s result. Bare loans and success-only bindings use the same admission proof, including through a capped alias. |
| 25. Try a client that branches on a provider’s result | Frozen failure, repaired in development | [Print queue](../trials/10-print/REPORT.md) failed admission with both providers. A second derivation through linked helpers admits the unchanged submission. |
| 26. Unify removal and compare stream providers | Complete for two ends and capped aliases | [Rolling window](../examples/library/rolling.v) reuses space after prefix removal. [Replacement](../V/CappedReplacement.lean) proves equal public receipts at each compiled stream call. |
| 27. Compute with words without borrowing an unrelated array | Complete for owning locals and conditions | The [queue](../trials/10-print/development/scalar.vlib) and [packet logger](../examples/library/packet-gaps.v) use direct expressions. [Tests](../tests/scalars.py) check shared values and costs. |
| 28. Pass computed words across boundaries | Complete for calls, loans and owning edits | [Frame padding](../examples/library/operands.vlib) matches the explicit-local proof on success and refusal. The [page checksum](../examples/library/checksum.v) passes expressions to both kinds of call from a pool. |
| 29. Make the module boundary explicit | Complete for explicit export lists | Use the [two ticket representations](../experimental/modularity/README.md). Keep one client source and published interface. Make a helper private without changing the proof, exporting the helper transitively or colliding with a client name. Preserve existing imports and reject attempts to leak a private payload. |
| 30. Test a user-defined bounded traversal | Complete for explicit visit limits | [Path compression, peak search and galloping search](#milestone-30-results) use the same scoped positions and pricing rules. Tree walks retain their completion proof. |
| 31. Rejoin checked paths | Complete for checked blocks and visits | [Sample drops and sorting](#milestone-31-results) exercise shared edits and nested positions. Expanded and factored traversals have identical charges and access traces. |
| 32. Extract a pure calculation without borrowing an array | Complete for single expressions | [Word functions](#milestone-32-results) work in array, owner and pool expressions with strict arguments, lexical scope and a checked body price. |
| 33. Let the same word test guard an edit in either order | Complete for single-array edits and element scans | [Branches and guards](#milestone-33-results) share continuations, preserve early returns and track a reserved slot on each path. |
| 34. Nest bounded traversals | Complete within one fixed-length array | [Selection sort](#milestone-34-results) keeps an outer address live across a suffix scan. Length-dependent prices compose. |
| 35. Check a static word provider | Complete for arity and work | [One scan](#milestone-35-results) accepts two layouts and two comparators under one resource ceiling. Layout and behavioral contracts remain experimental. |
| 36. Address independent buffers | Complete for fixed edits with one writable destination per loan | [Multi-buffer libraries](#milestone-36-results) use typed positions, nested visits, reader loans and reusable work and frame bounds. |
| 37. Try a library from the docs alone | Complete for fixed edits | [Change detection](../trials/12-changes/REPORT.md) passed on the first attempt with two interchangeable implementations. Both matched 150 data cases. The control exposed 80 wrong results. |
| 38. Compose abstract measures and guide the proof locally | Complete for single-constructor projections and owning checkpoints | [Paired tickets](#milestone-38-results) preserve both lower bounds behind an opaque bundle. One checked line recovers an inline proof that previously required another function call. |
| 39. Compare compiled calls | Complete for resolved owning calls and one linked array rewrite | [Provider replacement and array refinement](#milestone-39-results) distinguish common funding from equal results. |
| 40. Charge for progress in a loop | Complete for one forward stride | [Amortized visits](#milestone-40-results) bound a loop with occasional expensive iterations. |
| 41. Test algorithms in ordinary libraries | Complete for six examples | [Algorithm replays](#milestone-41-results) compare results and resource use. |
| 42–44. Use library owners for binary I/O | Complete for bounded dispatches | [Binary input](#milestone-42-results), [suspension](#milestone-43-results) and [recovery](#milestone-44-results) share accounting with owning calls. |
| 45. Link and fund an unchanged client | Complete for a closed example | [A source proof and a client exercise](#milestone-45-results) show what survives provider replacement. |
| 46. Reuse the source proof | Complete for two clients | [One proof pattern](#milestone-46-results) covers all starting arrays and words, including a client that branches on a public exit. |
| 47. Extract a calculation with an early exit | Complete for metered callers | [Guarded helpers](#milestone-47-results) work across a pool, an array edit and an owning function. Replacement preserves a common bound and can change the realized refund. |
| 48. Carry work through expression consumers | [Complete for the comparison](#milestone-48-results) | One guarded helper keeps its saving in a local, call argument, return and indexed edit. Array calls share frame preparation across success and refusal. |
| 49. Run a controller across a device boundary | [Hosted adapter tested](../experimental/device/README.md) | Drive the [indicator](Indicator.md) over a duplex socket, including reset, incomplete commands, disconnect and timeout. A standalone target still needs startup, storage and device support. |
| 50. Compare a controller on a target | [Two RV32 images tested](#milestone-50-results) | Boot the indicator and a modular rolling checksum in QEMU. Compare exit tags, every buffer word and live UART output. |
| 51. Close remaining expression gaps | [Complete for the comparison](Language.md#count-the-evaluations) | A branch, a stream and a batch save two steps per zero argument. The [tests](../tests/guarded_work.py) include refusal, preallocation, capped growth and a padded price. |
| 52. Connect source and target execution | [Scan arithmetic proved](#scan-results) | Prove that lowering preserves word calculations and checked memory access, including wrap and zero division. Compare measured dispatch work independently of source admission. |
| 53. Fund cleanup after replacement | [Proved for bare arrays and pairs](Verification.md#check-a-client-with-a-retry) | Pay for each drop at entry. Show the sufficient funding and actual costs under both links, including retry. |
| 54. Transfer funding across a retry | [Proved for the sample log](Verification.md#check-a-client-with-a-retry) | Use the public terms at both calls and relate the composition to each linked wrapper. |
| 55. Preserve sink identities | [Proved for rerouting](Verification.md#follow-two-sink-keys) | Track every active key, including repetitions. Test that a resource-compatible control can violate the invariant. |
| 56. Call a helper under a checked position | [Supported for fixed single-array helpers](Language.md#keeping-a-checked-position-across-a-call) | Keep the original checked positions, readers and spare slot. Compare direct and inline dispatch at [one reached call](Verification.md#follow-a-call-inside-a-visit). |
| 57. Extract a helper from an amortized visit | [Constant bounds and cursor checks](Language.md#keeping-a-checked-position-across-a-call) | [Meter collection](Interactions.md#extract-a-helper-from-an-amortized-loop) has a proof for both linked versions. [Packed readings](../tests/amortized_calls.py) exercise advancing, idle and final paths. |

Advance by demonstrated capability. If an experiment exposes a more basic obstruction, record the failing case and change the next milestone explicitly. Replays of known tasks remain development evidence.

## Milestone 8 results

The [latency review](../trials/04-latency/REPORT.md) passed 18/18 hidden cases with each provider on the first submission. The public pool summaries agreed on all pairs, with different actual work. The [client](../trials/04-latency/attempt/review.v.in) uses a rank derived inside V, the public selector and a report helper that returns a cutoff while emitting indices in input order. A separate 109-case sweep passed with both providers. The [second draw](../trials/05-clipping/REPORT.md) combined both selectors with an in-place transform and a run-length report. Both providers passed 22/22 cases plus 260 separate probes. Packing two results into a single word relied on the length limit.

The [next task](../trials/06-telemetry/REPORT.md) targeted a new owning library directly. Both implementations returned the right data and released all resources in 20/20 cases. The primary implementation reread consumed values. The built-in walk comparison required a closing scan costing up to 1,746 credits against a limit of 128. These failures move resumable library state ahead of pool reporting.

## Milestone 8a results

[Fixed loans returning a word](Ownership.md#keeping-a-returned-word) and [checked single-position access](Resources.md#checking-one-position) let a library compute its next position. The [first replay](../trials/06-telemetry/development/README.md) used two leading array elements to keep state. It matched all 238 prefixes but changed the layout and exceeded the space allowance in three fixtures.

[Linear word cells](Ownership.md#saving-words-across-calls) now carry state separately from the array. Saving prepays consumption. Taking a cell releases the space before the rest of the block. Three libraries use these operations with no compiler knowledge of their algorithms.

| Library | Grant to open / advance / close | Private cells | Peak frames |
| --- | --- | ---: | ---: |
| [Forward walk](../examples/library/word-walk.vlib) | 5 / 30 / 2 | 1 | 2 |
| [Segmented delta encoder](../examples/library/segmented-delta.vlib) | 8 / 46 / 2 | 2 | 2 |
| [Telemetry](../trials/06-telemetry/private/session.vlib) | 8 / 59 / 2 | 2 | 2 |

The [private-state replay](../trials/06-telemetry/private/README.md) passed all 20 endpoints and 238 prefixes on the original layout with the original limits. The diagnostic `trace-index` records evaluated indexed operations, including stores of unchanged values. The replay checks the exact sequence between call boundaries. Each live tick loads the next reading once. A confirmed alarm writes that slot and the previous one. Open, exhaustion and close have no indexed accesses. The [recorded results](../trials/06-telemetry/private/results.json) include success with two free cells and rejection with one.

The proofs cover bounds, ownership, initialization checks at each access and accounting. Library state invariants and the policy for visiting elements are documented and exercised by tests. There is no general source proof of those policies. The [built-in comparison](../examples/library/word-walk.v) still has advantages. Its advance takes at most 11 credits and one frame, and opening supports refusal. The ordinary library uses mandatory storage at entry. Keep both as benchmarks. A future unseen trial should freeze the interface again and use a fresh problem.

## Milestone 9 results

[Pool funding](Funding.md) reports work, minimum opening draw and the first limiting transfer. Both latency providers require 325,555 against a work bound of 325,444 on the 64-item case. At 325,554 the gate at transfer 75 needs 2,773 and has 2,772. [Lean](../V/Funding.lean) proves the boundary for an ordered sequence of transfers. [Tests](../tests/funding.py) cover scheduled draws, releases, cancellation, held credits, provider changes and deficits. Only guaranteed refunds fund later gates.

## Milestone 10 results

The [settlement experiment](Ownership.md#settlement-and-the-next-request) separated total cells from the distribution of capacity. The [new library](../examples/library/spare-retry.vlib) states which array retains three slots. [Reversing the acquisition order](../examples/library/spare-retry.v) moves the guarantee to the other array. In each case the retry succeeds with all five pool cells occupied. Both orders together spend 55 steps and use at most two frames.

[Lean](../V/LinearSpare.lean) proves that a covered output at the selected position supports every retry up to the guaranteed width with zero additional cells. The [tests](../tests/spare.py) cover permutation, fixed-length edits, filling, joins, private exits, sibling confusion and the consequences of weakening a published promise. [Explicit contracts](Ownership.md#spare-capacity-on-a-public-exit) hide stronger internal spare facts. The rest of the flow still depends on linked code.

## Milestone 10a results

The [capture client](../examples/library/variable-retry.v) verifies a grant of `capacity + 2*width + 20` and a peak of `2*capacity + width` with both the ticket provider and a direct reservation provider. The ticket example spends 68 steps and peaks at nine cells and three frames. The [regressions](../tests/variable_spare.py) change providers, move the selected buffer, weaken the public minimum and try substituting another parameter.

The [same interval rules](ResourceFlow.md#how-a-bound-crosses-a-call) distinguish an exact alias from a capped local for frame inference. A lower bound can survive a minimum when both operands support it. A general relationship between two different parameters remains open.

## Milestones 11 and 11a

The [blind submission](../trials/07-intake/REPORT.md) staged batches with three fallback routes. It could find a provisional record but had no way to remove it while keeping the original allocation. None of the complete scenarios involving successful staging passed. The three passes never required a record to be removed.

The [development replay](../trials/07-intake/development/README.md) used the existing checked-edit exits for suffix removal, generalized component framing to preserve a loan result and reused the element cursor in either direction. Five tickets on the direct provider cost 129 steps after either 17 or 1,025 previous words. The larger queue needed a grant of 15,508 instead of 388. Milestone 12 targets this gap. A programmer-supplied bound is useful if the checker validates it or enforces it at the loop boundary.

## Milestones 13 and 13a results

We prioritized modularity before scan pricing. A [separate control](../trials/07-intake/CONTROL.md) found two implementations with identical printed receipts and equal behavior whose callers received different proof outcomes. One provider's inferred paths excluded an expensive fallback. [Contract calls](Modularity.md) now discard that private evidence. A caller can rule out the fallback if both providers explicitly promise that refusal requires a positive request.

The [intake replay](../trials/07-intake/development/README.md#checking-the-provider-boundary) also exposed the cost of abstraction. One per-exit cap improved the bounds for finishing but left staging's worst case unchanged. The checker still verifies conformance against provider source. Separate interface artifacts and a general proof about replacing opaque representations remain open.

The [second comparison](../trials/07-intake/development/README.md#credit-and-storage-after-return) isolates the effects of a refusal debit and a success growth cap. Growth reduced the sample finish budget from 524 to 404 credits. The debit promise tightened a different branch. The [two-audit client](../examples/library/recheck.vlib) proves the peak space for one audit suffices for both, and a [failed reservation followed by a smaller request](../tests/residuals.py) needs the exact debit promise. All three use the existing sequencing rule.

A more detailed flow can exceed the checker's path limit earlier. This can leave a linked proof with a looser bound than a contract proof. The conservative fallback remains acceptable.

## Milestone 12 results

A [limited scan](Resources.md#limiting-a-scan) reads its limit once and stops after that many visits or at the end of the array. This is an execution rule. A plain conditional return still needs a full-length grant unless the checker can prove it always returns on the first visit. The new rule preserves all earlier writes and cannot run beyond the selected window.

The [intake replay](../trials/07-intake/development/README.md#limiting-the-numbering-scan) kept all 49 prefixes correct with each provider. Five tickets after 17 or 1,025 words now need and spend 123 credits with direct reservation and 129 with tickets. One fewer credit is rejected. The [alert client](../examples/library/window.vlib) counts and updates an opening window under a grant of `15*count + 15`, then acknowledges the three newest records under a grant of 28.

Checked word bounds cross private initialization, entry guards, forwarding calls and fixed ownership loans. A nonfinal call or earlier scan can still leave the checker with just the general length price. The checker also needs a single symbolic debit when both the length and the word price are useful. Keep these limitations visible in the next independent trial.

## Milestone 14 results

[Word scope tests](../tests/word_scope.py) compare standalone words with grouped fields, including a limit reassigned inside a scan and a guard before a fallible call. On a successful two-pass stream, testing a local copy must still pay to initialize the write pass. On refusal only the planning pass runs. A private guard can use a uniform estimate.

[Pool call tests](../tests/owner_alias.py) separate duplicate names from handle availability. The [alert library](../examples/library/window.vlib) groups each owning operation with its helpers. The same parser handles these declarations inside pools.

## Milestone 15 results

The [ingestion comparison](Interactions.md#following-a-refusal-across-calls) exposed a missing operation. An owning function could borrow a fixed helper and a preallocated stream, but could not borrow a single array for a fallible append. Both fallible loans now share [one rule](../V/FallibleLoan.lean) for the two exits, unchanged refusal, peak storage and immediate versus deferred refunds. They differ in the payload they return and the bounds their implementations can justify.

[Five scenarios](../tests/ingest.py) pass through all four call paths. Linked and contract traces match even where a tighter grant is provable only with linked evidence. [Boundary checks](../tests/loan_shapes.py) reject underfunded calls before recovery and cover the first allocation from zero capacity. A growing loan can discard a scalar. Binding that scalar in the success arm of an owning match remains open because it has no value on refusal.

## Milestones 16 and 17 results

In [audited reports](../trials/08-reports/REPORT.md), a fresh implementer used only the public interface to update two arrays under a shared space limit. The two providers differ by one local copy. The caller's estimates agreed while actual work differed by two, four or six steps. A misplaced import in an optional smoke test prompted a [documentation change](Interactions.md#words-and-declarations).

The [composition proof](Modularity.md#composing-a-funded-caller) separates progress from bounds on successful runs. It covers the typed operations behind the trial and the pool's admission checks. The compiler and typed model agreed in 378 comparisons. The typed client supplies the general substitution proof.

## Milestone 18 results

[Elaboration](Modularity.md#what-the-compiler-proves) now carries progress evidence for the code it returns. At that milestone the [workload audit](../Workloads.lean) counted 52 of 56 owning library functions with a proof for every free-space allowance. The four exceptions open or advance [word walks](../examples/library/word-walk.vlib) and [segmented delta encoders](../examples/library/segmented-delta.vlib). Each opening genuinely needs cells. Each advance releases enough cells to save its new state. These became the positive and negative examples for milestone 19.

The [readiness study](../experimental/continuations/README.md) supplied a general theorem and a [pool retry regression](Modularity.md#why-the-rest-of-the-pool-needs-checking). The [economy replay](../experimental/economy/README.md) now distinguishes a linked debit from a published refund guarantee. Existing clauses can express the guarantee. Keep settlement policies isolated and use these concrete obstructions before starting another study.

## Milestone 18a results

The LAS ticket experiment exposed an interface that could be satisfied by reserving zero slots. [Named measures](Ownership.md#named-measures-on-opaque-owners) now reject that replacement and prove the retry using only the published contracts. The [second client](../examples/library/allowance.v) tracks spare capacity in an array across a private pair and a permutation. The [proof](Modularity.md#how-a-measure-crosses-an-opaque-boundary) supports word-sized lower bounds on existing resources. A representation-independent interface and arbitrary library invariants remain open.

## Milestone 18b results

The [stock trial](../trials/09-stock/REPORT.md) exercised opaque pairs, reordering, projected loans and refusal with zero free cells. Both authors independently chose almost the same representation and algorithm. Neither needed a named measure or an allocation. The [control](../trials/09-stock/modular.json) shows that even identical work and a correct exit tag can hide a wrong update. Keep functional checks independent of the resource proof. Neither library needed mandatory storage.

## Milestone 19 results

[The compiler](Modularity.md#what-the-compiler-proves) infers a sufficient free-cell allowance for every owning function. The [workload audit](../Workloads.lean) found 58 of 60 library functions can respond even in a full pool. Opening a word walk needs one free cell and opening a segmented delta encoder needs two. Both advances now have zero allowances. The [private telemetry replay](../trials/06-telemetry/private/README.md) also proves zero for tick while preserving observations across all 238 prefixes.

[Tests](../tests/saved_words.py) exercise repeated saves, branch choices, growth before a save and a scratch scope where zero free cells works, one fails and two suffice. [The proof](ResourceFlow.md#free-cells-needed-for-progress) gives a sufficient threshold. The pool keeps checking individual runs below it. Two implementations with identical public ceilings can have different thresholds. At this milestone the checker obtained progress evidence from each selected implementation, even on a contract call.

## Milestone 20 results

[Public progress clauses](Modularity.md#publishing-progress) let a provider promise a sufficient allowance in free pool cells. The earlier all-space proof is now the zero case of [one substitution relation](../V/LinearComposition.lean). [The typed nested caller](../Workloads/Linear.lean) reuses the first wrapper's receipt bounds and the shared allowance after substitution. The [source tests](../tests/saved_words.py) confirm both nested calls retain the same summaries, even though one execution costs three steps and the other six. Only one provider can truthfully promise zero free cells.

The [delta block example](../examples/library/delta-block.v) uses contract calls throughout. Two free cells fund opening, four advances and closing. The [trace](../examples/library/delta-block.out) returns both cells and spends the entire 197-credit call budget. Both resumable libraries publish allowances for starting, advancing and finishing. Existing providers can omit the clause. Their progress evidence remains specific to the linked implementation.

At this milestone a provider could edit its declaration along with its implementation. A weaker promise might still satisfy a particular client.

## Milestone 21 results

[Checking a replacement](Modularity.md#checking-a-replacement) uses the public contract of a separate reference library. The same Lean interface used at `call contract` now certifies both providers. A replacement may publish a smaller sufficient allowance. The first rule conservatively fixes the compiled receipt clauses. It checks the visibility of nested constructors and the names and projections of opaque measures, which are missing from the typed ports alone.

A [direct append](../examples/library/sample-log.vlib) and a [buffered append](../examples/library/sample-log-buffered.vlib) satisfy one contract. With 13 pool cells the [first client](../examples/library/sample-log.v) records ten readings with one and a single fallback reading with the other. Both meet the same resource bounds. The [second client](../examples/library/sample-log-pair.v) makes a change to a sibling conditional on first-attempt success. Both the log and its sibling can therefore differ under replacement. [Tests](../tests/provider_example.py) check the data, work, inferred bounds and cleanup.

## Milestone 22 results

[Owning loans](Ownership.md#using-a-word-only-on-success) use the pool's `then word` spelling. A [typed success payload](../V/LinearDelivery.lean) carries the result from the same execution that produced the returned array. Refusal carries only the owner. The caller regains the complete product before choosing a block. Fixed and growing calls share a word binder and the ordinary sequencing proof, including the allowance needed for a later `save`.

Run `lake exe v explore examples/library/journal-index.v --cells 5,6`. With five cells the caller keeps the old journal and check word and pays 14 steps for the refused call. With six the append succeeds and returns zero, which the caller writes to the index. If the index is empty, the library reports a separate exit with the new record still in the journal. [Replacement tests](../tests/loan_completion.py) bypass the forwarding helper under the same public contract. This saves three steps in each tested case and leaves the client's inferred bounds unchanged.

## Milestone 23 results

The [heartbeat comparison](Interactions.md#did-the-report-get-written) puts one enable test in two places. A stream can return early with `ok` even if its destination is empty. An unguarded report would have returned `short`. Both the [summary](../V/Stream.lean) and [loan checker](../V/LinearLoanElaboration.lean) now consult the same commit certificate. A final `commit` statement alone cannot justify a definite write.

When the decision is public, an ordinary owning function can make it before borrowing. This lets the library expose three exits and publish different debit bounds without adding a primitive. A caller cannot move a decision about private state across the boundary this way. Keep that restriction until a library needs to export the decision and can provide evidence for it.

## Milestone 24 results

The first probe found no source program with both a returned word and the required one-reader preallocation proof. General output scripts can compute a word but plan allocations in a separate pass. Preallocated batches could only finish with a void call. [Forwarding a fixed helper’s result](../V/BatchFinish.lean) now fills that gap. The final helper still takes only the destination. The loan also admits fixed-length batches with zero growth.

The [sample capture program](../examples/library/sample-capture.v) uses the returned word to update another owner. The [tests](../tests/stream_completion.py) substitute a provider that returns one in place of the true zero checksum. It satisfies both published resource contracts. The first consumer needs 58 credits with either provider. A second consumer branches on the answer. Its concrete entry quotes differ, 57 versus 51, while both verify the same bound of `12*capacity + 21`. [The compositional proof](ResourceFlow.md) covers the bound. Clients still need an independent specification of what a word means.

## Milestones 25 and 26 results

In the [frozen queue trial](../trials/10-print/REPORT.md), two maximum-word charges through a helper prevented a linear grant proof. A second checked price uses the capacity at each trim. The compiler tries it through linked calls and stops at the public contract boundary. The original submission then passed all 99 prefixes with both providers. Its shift still assumed a word could index the entire array.

The [revised client](../trials/10-print/development/client.vlib) removes a prefix at all three call sites with the same checked helper. Its grant dropped from `280*capacity + 200` to `84*capacity + 108`. Both providers pass `--against` and all schedules. A third provider returning a wrong word passes the receipt check and fails 22 schedules. Keep testing data agreements independently.

## Milestone 27 results

[Direct scalar expressions](Ownership.md#scalar-expressions) removed three helper loans from the print queue. Across the 99 calls each provider saved 1,058 steps. All 99 prefix observations and 26 opening-credit checks passed per provider. The [packet gap logger](../examples/library/packet-gaps.v) separately exercises unsigned wraparound, clipping, skipped writes and charged allocation refusal in one frame.

Array and owning functions share syntax, word operators and the expression cost. Owning expressions also track ceilings needed to use exact counts as words. At this stage, owning operands required a named binding and pools had a separate count grammar.

## Milestone 28 results

The [same expression traversal](../V/WordExpr.lean) now handles all three contexts. [Twenty comparisons](../tests/scalars.py) check value and cost against independent expectations in each. Pool calls share a single source operation and the [same argument proof](../V/Transfer.lean) for literals, live words and computed values. Owning operands lower to ordinary bindings before transfer. [Tests](../tests/operands.py) compare funding, proof summaries and execution with explicit bindings.

[Frame padding](../examples/library/operands.v) needs and spends 18 credits when the allocation fits. With one fewer cell it needs 16, spends 14, and returns two. The [checksum](../examples/library/checksum.v) instead computes its check word inside the successful arm. Refusal still pays for the initial scan.

[Partition search](../V/Partition.lean) now uses the indexed traversal continuation. Lean checked the old and new definitions for all continuations. Milestone 30 adopted the general traversal interpreter for tree walks. Its partition adapter remains experimental. The [ticket experiment](Modularity.md#choosing-a-boundary-when-a-representation-changes) also showed why the replacement check should stay strict for live owners. Milestone 29 addresses what a client can import from behind an adapter.

## Milestone 29 results

[Explicit exports](Language.md#files-and-checking) allow the ticket adapter to hide its dependencies. The same client, published interface and saved trace work with both providers even when the provider defines a helper called `install`, also the name of the client’s policy. [Tests](../tests/exports.py) cover direct imports, re-exports, collisions, private types, capped streams and hidden invalid definitions. Replacement of a live ticket by one with another representation remains open.

The [LLVM experiment](../experimental/llvm/README.md) separately checks an optimizer proposal against V semantics and rechecks the source contract and caller. The first example folded literal-add chains.

## Milestone 30 results

The [bounded visit](Language.md#bounded-visits) lets a library pick its next position from a loaded value. [Path compression](../examples/library/links.vlib) follows arbitrary parent pointers, including cycles. A second pass edits links only after finding a root. Its owning wrapper proves a grant of `25*capacity + 20`, zero extra cells and two frames. [Peak search](../examples/library/peak.vlib) holds two checked neighbors at once. [Galloping search](../examples/library/gallop.vlib) brackets a key exponentially, then bisects. The two tested limits gave identical results and probes on 307 searches. The tighter version reserves 158 credits on six words, down from 883.

[The scan interpreter](../V/Scan.lean) separates the work bound from a proof that the algorithm finishes. Authors of bounded visits must handle exhaustion. [Tree walks](../experimental/traversal/README.md) additionally prove a halving measure and agreement with their earlier implementation. The three libraries are development examples. Their functional tests are separate from V's resource proofs.

**Parallel experiment.** [LLVM guard elimination](../experimental/llvm/README.md) brings a four-step body under a three-step promise. Both paths return successfully.

## Milestone 31 results

A word or position check inside a [checked block](Language.md#checked-blocks) can now share the following statements. The [path proof](../V/IndexPath.lean) shows that either arm can edit the state before the tail runs in its original address scope. A visit that takes `next;` or `break;` skips the tail. [Tests](../tests/join.py) compare charges and accesses with fully expanded source for all three traversal forms. [Galloping search](../examples/library/gallop.vlib) now shares its upper-bound update between an absent midpoint and a successful comparison.

The old standalone index interpreter has been replaced by the same checked paths, with a free exit. A [three-word sorting network](../examples/library/network.vlib) now uses two checked positions without a loop. [Tests](../tests/checked_index.py) cover short arrays, duplicates, maximal words and an untouched suffix. The network reserves 75 steps and takes two frames.

**Control-flow gap.** Inside an index check, a word condition can guard an edit. At the outer level of a single-array function the same word condition still has restricted forms. Allow a cheap filter to skip an address check entirely. Compare both orders on missing positions and disabled edits. Preserve the difference in charges, including paths that return early. Keep growing calls and element loans subject to their current checks.

**Parallel experiment.** [LLVM load reuse](../experimental/llvm/README.md#can-llvm-reuse-a-checked-load) reduces work on a hit from 13 to 11. A miss still costs four. The proof covers the compiled V pair. The decoder accepts one exact LLVM result. A meaningful next test would distinguish a safe repeated read from an intervening write through a potentially equal address.

## Milestone 32 results

The language review exposed an obstruction more basic than rearranging guards. Authors could compute with words but could not name a calculation without lending an unrelated owner. The [word function](Language.md#word-functions) now performs that extraction. [One definition](../examples/library/temperature-offset.vlib) is used in three contexts. Its complete client consumes 50 steps. A separate zero-frame client exercises arithmetic without opening an array.

[Word linking](../V/WordLink.lean) checks every definition in its own scope and proves that the price for any argument list fits the argument costs plus the declared ceiling. [Preflight](../V/Transfer.lean) checks operand funding before evaluating potentially expensive expressions. [Regression tests](../tests/word_functions.py) include a short chain whose nested calls would cost hundreds of thousands of steps. An owner’s analysis can lose useful range information at the result. Subsequent milestones extend the initial expression body and check static replacements.

**Parallel experiment.** [An intervening store](../experimental/llvm/README.md#can-a-load-survive-an-intervening-store) exposed a cheaper implementation that meets its resource bound and leaves the same buffer but returns the wrong word when two addresses coincide. The Lean proof covers the two V address formulas in the experiment. Keep the result and exit checks alongside storage and resource checks.

## Milestone 33 results

[Private words](../V/ArrayFrame.lean) now initialize in the same order in array functions and pure helpers. The latter still return one expression at a fixed price. [Counters](../examples/library/counters.vlib) uses a pure saturating addition inside a guarded position check, then a conditional scan. Testing a disabled update before the address check saves two steps. An invalid position with a nonzero amount favors the opposite order by two steps.

[Branch tests](../tests/ordinary_blocks.py) cover early exits, a shared suffix after 48 choices, and a computed guard before a fallible reservation. Entering the guard and returning costs five steps. Reaching a refused reservation costs six. A branch that already appended can return before the common append. Removing the return fails checking.

## Milestone 34 results

The [checked path interpreter](../V/IndexPath.lean) uses natural prices for tree walks and amortized visits and symbolic prices for standalone edits and ordinary bounded visits. A nested loop retains the enclosing address scope and consumes its own control decisions. [Selection sort](../examples/library/selection-sort.vlib) checks at `23*n*n + 19*n + 12` steps and one frame. [Tests](../tests/nested_visits.py) check data, access order, exact charges, zero visits, three levels and scope errors. The resource proof bounds even an exhausted traversal. Correct sorting still depends on the algorithm and word-addressable positions.

## Milestone 35 results

[Static word replacement](Modularity.md#checking-a-replacement) checks arity and price, including calls hidden behind exports. A six-step comparator fails against the four-step reference. The [experiment](../experimental/generic/README.md) links a single scan against all four layout and comparison combinations. Each needs 238 credits at entry. Actual work varies from 151 to 229. The pair layout alternates cheap and expensive visits, while the bound allows every visit to take the expensive path. A useful next experiment should check two instantiations in the same library and expose incomplete records through the interface. Runtime function values and record types remain open.

## Milestone 36 results

The [checked path](../V/IndexPath.lean) records the buffer of each checked position. Bounds use the sum of all initialized lengths. Inner and outer loops can each iterate over a different buffer. [Matrix multiplication](../examples/library/matrix.vlib) checks a complete dot product before writing. The example reserves 5,008 body steps and spends 460. A repeated reader is legal in a pool. The destination may never alias a reader.

The [owning loan proof](../V/LinearFixedStreamLoan.lean) restores an arbitrary nonempty row of readers with their values intact. Fixed loans carry an explicit success and storage proof. An output rate of zero alone leaves the published exits of an older stream unchanged. [Partition](../examples/library/split-runs.vlib) borrows both sides in turn, proving a two-frame bound, zero growth and progress without spare cells. Simultaneous writable loans remain open.

The [fixed comparison](../V/FixedReplacement.lean) checks both single-array and multi-input edits. [Two gather implementations](../tests/indexed_inputs.py) drive the same traversal by different lengths. Their grants and data agree, while an unequal length changes the final probe and refund. The [guided histogram exercise](../trials/11-histogram/REPORT.md) passed on its first submission. The updated [CLI tests](../tests/first_use.py) also cover choosing a command for the wrong kind of declaration.

## Milestone 38 results

The LAS paired-ticket exercise exposed two independent problems. The original checker at `6038074` rejected a private wrapper that forwarded the measures of two imported tickets. It also rejected the inline writer even with its inputs exposed. The four alternatives for each reservation give sixteen combinations. One more arm can trigger the [conservative merge](../V/LinearFlow.lean). The LAS diagnostic reconstructed that mechanism with the path combinators. It did not instrument the compiler.

We replayed the supplied sources with both providers and changed one line of the inline body by inserting `checkpoint spare first >= data;` between writes. Here `c` denotes the incoming capacity measure, `d` the record count and `i` the index count.

| Original exercise | Inferred grant | Frames | Pool work for (3, 2) at seven cells |
| --- | --- | ---: | ---: |
| Inline, requested budget removed | `31*c + 12*d + 6*i + 45` | 4 | 47 |
| Extract index write into a helper | `4*c + 3*d + 2*i + 48` | 5 | 50 |
| Inline with checkpoint | `4*c + 3*d + 2*i + 45` | 4 | 47 |

All 112 layouts per provider gave identical execution traces for the two inline versions. The extracted one spent three extra steps in every case. The annotated version met the original storage bound of `8*c + 3*d + i`. We kept the existing path limit. Checkpoints change when V combines proofs and cannot assert a fact without evidence.

The repository's [paired booking library](../examples/library/paired-booking.vlib) also closes the exposed pair behind `Bundle`. Its [client](../examples/library/paired-booking.v) includes the wrapping and opening operations, so its prices differ from the table. [Provider tests](../tests/paired_booking.py) cover the same grid of widths zero through three and pool sizes two through eight. [Checkpoint tests](../tests/checkpoints.py) compare traces with and without annotations, check the funding threshold and reject missing or misplaced guarantees. A bundle prevents clients from mixing its components while sealed. Proving the provenance of arbitrary exposed pairs remains open.

## Milestone 39 results

[Word expressions](Language.md) now supply array and pool pushes, including nested word calls. Immediate equality guards have a consistent price in either operand order. A closed pool reports the [frame depth it needs to enter](Resources.md#metering-across-contexts), including branches that a particular run skips.

The [replacement proof](Modularity.md#how-far-the-proofs-reach) now connects the executable provider comparison to the settlement of a resolved client binding. The [linked client](#milestone-45-results) derives those lookups for one example. For arrays the proof compares observable results at equal free space, including refusal. One linked optimization saves three steps on success and one on refusal. A general optimization pass still needs a proof that it selects only transformations satisfying that relation.

The [descriptor exercise](../trials/13-cross-model/development/README.md) exposed a useful target for annotations. Account for a bounded number of expensive visits without splitting one efficient iteration into two. The test should keep the faster loop intact, meet its published bound, and reject a false limit on expensive visits.

## Milestone 40 results

[Amortized visits](Resources.md#amortized-visits) now let the author name a cursor and a stride. V proves enough progress on the expensive paths to lower the estimate. In the [descriptor follow-up](../trials/13-cross-model/development/README.md#follow-up-with-a-checked-progress-annotation) one clause reduced the split ceiling from `181*n + 57` to `144*n + 92` at identical execution cost. The same proof prices [a mix of decoding and checksum visits](../examples/library/packed-reads.v) and a [shared reader](../tests/visit_budget.py).

The proof currently recognizes one forward stride with explicit overflow and slot checks. Next test whether evidence can cross a helper boundary without losing the checked cursor facts. Keep the existing rejection of changed or wrapped cursors. The descriptor exercise also exposed an avoidable cost difference between testing a word for zero and using the empty arm of a nonzero test.

## Milestone 41 results

[Six algorithms](../examples/Algorithms.md) exercise the existing language through ordinary libraries. These are development examples with differential tests. They do not count as independent trials.

- **Precision across calls.** The disjoint-set library publishes `58*bits(n) + 107` for union. A valid edge in the Kruskal session needs `58*bits(n) + 128` in a concrete run. The session publishes `58*capacity + 212` for all edges. Use this pair to test whether an owning contract can preserve a logarithmic loan bound through a private representation.
- **Shape and scratch.** Edit distance uses one row but prices a square of the sum of lengths. A short pattern in a long text exposes the difference. The search wrapper takes an explicit row limit to bound a computed reservation. The kernel also counts pattern words before its first write to reject a short row without changing it. Try carrying checked lengths across the loan before adding more loop syntax.
- **Failure behavior.** A refused median insertion preserves both heap layouts. The codec validates a record before editing. The resource checker bounds these paths. Tests still have to establish what data survives them on the cases exercised. A future preservation contract should distinguish unchanged contents from unchanged capacity.

## Milestone 42 results

[Binary pipes](Pipes.md) run the same owning handler in a pool, on stdin and under a replay with partial writes. The handler pays for computation. The driver counts transfer attempts and accepted bytes separately. A blocked write preserves the pending suffix and consumes an attempt. The opening quote covers all byte values and EOF for the fixed buffer shape.

## Milestone 43 results

The [line-numbering service](Pipes.md#suspend-while-the-writer-is-busy) writes its prefix while the first byte lives in an opaque linear owner. Resume and cancellation are ordinary checked functions. The driver accepts a public row of named exits in any order, uses the existing flow summary to cover private continuation states, and composes settled credits to reconstruct the minimum opening balance. The old deframer still quotes 2,525 steps at width eight.

The two services need no new primitive continuation type. On failure the first adapter cancelled the suspended operation and closed the session.

## Milestone 44 results

[Partial-write recovery](Pipes.md#redirect-a-partial-write) gives V two opaque linear sinks. The host alone can introduce a sink. Ordinary products, reordering, public exits and contract calls express both tested policies. The driver retains the pending cursor and the saved byte while the policy runs. Redirecting changes the destination without changing the pending suffix. Recovery is limited to attempts with known zero progress.

The next question is what can be promised about delivery when a transport cannot report the accepted length. Keep ambiguous errors terminal until there is a protocol for acknowledgments. Readiness, host memory, OS costs and elapsed time remain outside the receipt.

## Milestone 45 results

The [review](ProjectReview.md) identified two failures on rejected operations. A push now checks the price of its operand before evaluation. A pipe preserves completed receipts through validation failures, including a resume that has already consumed the suspension. [Capped batches](Resources.md#calling-different-helpers-below-and-at-a-limit) compose fixed edits around one growing call. The example with an extra empty helper now reports the additional dispatch cost.

[One linked client](Modularity.md#from-source-declarations-to-settlement) proves both lookups from source declarations. The [enrollment exercise](../trials/14-enrollment/REPORT.md) tests a richer client outside that proof. Both providers passed 133 schedules with different work throughout. The author predicted the contents and spare capacity on cancellation and gave a sufficient draw. [Explore](Modularity.md#reading-a-call-allowance) shows the sufficient grant, space and frame requirements with each linked receipt.

## Milestone 46 results

[Two linked clients](Modularity.md#from-source-declarations-to-settlement) now share a proof from checked provider replacement to settlement at any funded prefix. For the first client, Lean also proves that giving it one fewer free cell separates the providers. For the second, the same sufficient allowance admits both a successful append and a charged refusal. A caller can budget for the binding while still needing to handle either result.

The [common proof](../V/SourceBinding.lean) uses the same declaration for the executable body and the allowance shown by `explore`. Each client still needs a proof that its source compiles to the expected blocks. A library-defined exit type would test the next boundary beyond the built-in reservation.

## Milestone 47 results

[Guarded word helpers](Language.md#returning-early-from-a-word-function) share fallthrough and reachability checks with array visits. The [replacement experiment](../tests/word_returns.py) uses two implementations of the same five-step helper. One saves two steps on zero. Both admit the same callers. A draw that needs the private saving to pay for a later drop fails under both links. [Lean](../V/ReplacementProgress.lean) proves composition for a timed local with the same upper price even if its result and spending change. The other consumers of word expressions still need systematic coverage.

The [indicator](Indicator.md) is a complete control loop on the host. Extracting its decision into an early-returning helper brought the per-event allowance from 105 to 88 steps. Direct slot comparisons reduce the ceiling again to 82. The ten-byte replay fell from 982 through 833 to 785 steps, with the same 14 output bytes and no growth. The [closed startup trace](../examples/io/indicator.out) needs nine cells to construct an eight-cell working set. The direct pipe handler uses two frames. The V wrapper for the closed run uses three.

**Embedded readiness.** V can express the state machine, budget each dispatch and exercise transport failures. The host currently supplies storage and device events. For a standalone target, demonstrate a freestanding build, a bounded startup and memory layout, and an adapter for input and output. Compare the replay at the device boundary and measure stack, storage and timing on the target. The abstract step bound does not establish a deadline.

## Milestone 48 results

The [comparison](../tests/expression_work.py) runs two five-step helpers with identical values. One saves two steps on zero. Across ten such evaluations the program spends 87 or 107 steps. The earlier compiler reported 105 for the cheaper helper because only the pool local showed the saving. Results, final capacity and published prices agree.

[Frame preparation](../V/ArrayFrame.lean) now produces values, work and evidence together. Forwarding a call and continuing after it use the same evaluator. The [refinement proof](../V/ArrayRefinement.lean) allows a variable argument charge when removing a dispatch or forwarding a result. A failed nested append in the comparison spends 13 of 21 steps. The refusal saves four and the two short computations save two each. The [pool admission test](Resources.md#composing-array-functions) separates immediate refunds from savings visible only at settlement.

The [virtual device](../experimental/device/README.md) exercises the indicator through a socket. The lamp applies a command only after receiving its line ending. Cutting delivery halfway through an off command leaves the previous command in force until the adapter disconnects and turns the lamp off. This shutdown policy belongs to the adapter. A physical port must implement its own.

## Milestone 50 results

The [freestanding experiment](../experimental/rv32/README.md) lowers two existing language constructs directly into machine code. A handler lends one buffer at a time and returns both owners under a named exit. The new IR keeps those operations visible to the evaluator and LLVM emitter. The backend reuses the source checker and the same module identities, including private helper names that collide across imports.

The [indicator](Indicator.md) and [packet statistics](../experimental/rv32/packet/packet.vlib) matched the reference at all 1,038 tested dispatches in QEMU. The live driver uses a polling UART. A separate instrumented image can seed arbitrary state and report the full result. The live indicator uses 508 bytes of code and 24 bytes of BSS in this build. Its 82-step allowance continues to apply to the abstract machine. Machine-code equivalence, target timing guarantees and real device integration remain open.

## Scan results

[Element scans](../experimental/rv32/README.md#scan-semantics-and-proof-boundary) now reach RV32. The source evaluator and IR interpreter share an in-bounds traversal. A Lean proof relates the emitted cursor calculation in a word model to the source index. The whole visit still requires a simulation proof. The line editor and limb arithmetic test add 391 dispatches to the target replay. Clearing a buffer exposed a dependency on `memset`, now supplied as a stackless target routine.

The editor also exposed a source issue. A limit returned by a loan lost its useful bound when it went out of scope. The [existing retry for trims](Ownership.md) now chooses a capacity-based estimate for limited scans too. Both estimates remain available to a concrete call. No syntax change was needed.

## Generalization

Keep the built-in walk as an exercised benchmark. The library version still needs more work and a second frame and cannot recover from a failed opening allocation. The report loan and direct prefix update share a cursor writer while charging for different numbers of inputs and different scan obligations. The [readiness](../experimental/continuations/README.md) and [economy](../experimental/economy/README.md) studies stay outside the compiler. A claim about an owner's existing spare capacity survives changes to other live allocations. A claim about all requests that fit right now does not.

For future trials, freeze the checker and provider boundaries before a separate author selects a task. Score the first implementation against both providers before changing the language. Inspect refusal, retained obligations and the resources needed by a subsequent caller. Try a library implementation first. Seek a second independent use before proposing syntax and keep unresolved proposals in [isolated studies](../experimental/README.md).

## Milestone 6 results

1. **Fixed-length calls work.** The [stereo codec](../examples/library/stereo-codec.vlib) borrows an existing helper once per channel. The [split capacity proof](../V/PairPrice.lean) cuts the grant estimate from `18*capacity + 10` to `9*capacity + 10`. [Execution equivalence](../V/PairEquivalence.lean) covers both refunds and budget errors. The complete round trip spends 126 steps.
2. **Concrete streams work with one shared reader.** The [relay](../examples/library/relay.v) preserves both owners on refusal. The [compact recording policy](../examples/library/log-policy.vlib) retries inside the function. It proves a grant of `15*capacity + 16` for two attempts because only a cheap refusal reaches the second call. [Loan tests](../tests/loan.py) and [relay tests](../tests/relay.py) cover missing work, frame limits, simultaneous storage, untouched siblings and all three policy exits.
3. **Nested public calls work for affine grants.** The [one-word regression](../tests/nested.py) isolates the refund rule. The provider spends nine of 18 body steps on success. A nested caller that needs one of those nine extra steps for a match or cleanup is rejected. On refusal, a cap of three guarantees at least 15 back. The [recording client](../examples/library/contract-log.v) uses that rule across two ownership functions. Three implementations fit the same 107-step preflight and spend 70, 68 and 74 steps. [Lean](../V/NestedSubstitution.lean) proves equality of the public loan observations, including failed gates. Actual data, exact output length and spending may differ.
4. **Quadratic grants compose.** The [ranking library](../examples/library/ranked.vlib) retries with a different selector. Both providers meet the same 1,719-step pool budget and use eight peak cells and five frames on the compact path. The heap spends 206 steps and insertion spends 176. The [forecast](../examples/library/forecast.vlib) grows the input first. The checker infers the mixed capacity and count term without hints. [Tests](../tests/ranked.py) cover both providers and all exits. [Lean](../V/LinearTime.lean) proves substitution through degree two. The [arithmetic regression](../Workloads/Hints.lean) checks repeated doubling and shared arguments.
5. **Two-reader report loans work.** The [parcel report](../examples/library/parcel-report.v) and [heartbeat monitor](../examples/library/heartbeat.v) update two and four fields. The [receipt proof](../V/LinearCommit.lean) preserves both readers, any report suffix and the whole report on refusal. The [loan tests](../tests/loan.py) distinguish a two-step refusal from the larger entry grant of an explicitly padded helper.
6. **Both selectors and the scan compose.** The [audit](../examples/library/audit.vlib) uses [checked permutations](../V/LinearReorder.lean) to share the weights sequentially and return all four arrays on each exit. [Tests](../tests/audit.py) pass the 14 parcel fixtures and four controls with each provider using the original spare space. They also check short reports and held credits. The sample pool needs 9,487 steps, 21 cells and four frames. Heap and insertion spend 1,118 and 1,069 steps respectively. These are development replays. The new harness checks observable results and resource balances, while the original pool replay also checks individual selector calls.
7. **Exit prices survive products.** [Resource flow](ResourceFlow.md) now carries both components' tags across focus, calls and permutations. `Audit.Short` saves `180*capacity + 18` in its inferred upper bound compared with `Ready`. The first selector refusal limits net debit to ten. The [forecast regression](../tests/ranked.py) verifies a mixed coefficient of 154, down from 308. [Product tests](../tests/focus.py) check the independent sibling outcomes and admission with a known input tag.
8. **The library owns the count and the scratch.** [auditWeights](../examples/library/parcel-audit.vlib) takes two arrays, a limit and a tolerance. It acquires both work arrays inside the positive branch and releases them on every normal exit, including partial allocation. The [new sample](../examples/library/parcel-audit.out) spends 1,125 steps from a pool of 9,494, peaks at 20 cells and needs five frames. Compared with the four-array sample this saves a cell and costs seven steps and one frame. The zero-pair call on seven weights now needs and spends 17 steps, down from a grant of 9,179 and spending of 41. A [checked guard](Ownership.md#local-words-and-scratch-storage) certifies the 17-step ceiling for every zero limit.
9. **Two unrelated clients exercise the scopes.** [Parcel tests](../tests/parcel_audit.py) replay all 18 development inputs and 12 additional cases per provider with identical public preflight results. [Job preview](../examples/library/preview.vlib) sorts into a temporary buffer, computes saturating completion times there and appends them to a growing report. With 12 cells the last allocation is refused, even though the final result occupies only nine. With 13 cells it succeeds. Its zero-limit guard verifies nine steps, no additional cells and one frame. These are development examples. The [original trial](../trials/03-parcel-audit/REPORT.md) remains scored as run.

## Milestone 7 results

The [retention proof](ResourceFlow.md#which-cells-survive-a-scratch-scope) tracks array storage through products, alternatives and scoped releases. The checker's general estimate for the parcel wrapper retains the peak of `3*capacity + 8`. Its `Ready` growth bound fell from `3*capacity + 6` to zero. Every other exit also has zero growth. Job preview retains possible report growth only on success. A swapped, grown scratch array can still escape with its storage charged.

The [follow-up probe](../tests/parcel_audit.py) compares two wrappers. Both run the audit, match its result and focus the weights on success. One also clamps the weights to the supplied ceiling. That call costs `8*n + 3` for `n` initialized weights. On seven weights the grant rises from 9,468 to 9,527 and work rises by exactly 59 steps. The difference between the two general grant estimates fell from `32*capacity + 51` to `8*capacity + 3`, or from 403 to 91 at entry capacity 11. Reaching 59 requires the initialized length of the selected array. Both providers use the same budgets.

The proof is conservative when even one output component is untracked. It cannot yet separate the retained share of a growing report from the released share of a growing temporary array on that same exit.

## Milestone 5 results

[Owner products](Ownership.md#paired-owners) let the [stereo library](../examples/library/duplex.vlib) acquire both channels or cancel the first after a partial failure. The [print client](../examples/library/spool.v) returns three nested owners and resolves them separately. [Tests](../tests/duplex.py) cover repeated handles, constructor privacy, refusal, exact peaks and distinct exit prices.

[Resumable walks](Ownership.md#resumable-walks) keep a position cell and one cleanup credit per active buffer. The [lighting client](../examples/library/lights.v) carries two scans in one object. The [label editor](../examples/library/labels.v) stops before editing the last character. [Lean](../V/Walk.lean) proves progress, completion and the contents returned by cancellation for a fixed edit. [Tests](../tests/walk.py) check 45 cancellation points, including empty buffers and the final yield. The controller also runs with space for zero, one or two walks.

A focused block keeps the selected component’s tags and immutable word tests. Its prices can still use the whole product footprint, and the checker discards room tests that belong to one buffer. A walk saves one element position. Arbitrary suspended call stacks and scheduling guarantees remain open.

## Milestones 4 and 4a results

A separate implementer used the [public contract](../trials/03-parcel-audit/public/API.md) without inspecting provider code. The [frozen client](../trials/03-parcel-audit/attempt/audit.v.template) met 13 of 14 cases with each provider. All checked resource summaries agreed across providers. Passing a host-computed pair limit made all 14 succeed. That diagnostic comparison falls outside the trial rules.

The [development client](../trials/03-parcel-audit/DEVELOPMENT.md) passes all 14 original cases and four controls with each provider. The count, branch decisions and status are now V values. Successful positive audits commit the report in one scan. A refusal skips the scan and preserves both fields. Quoting a short report reserves two body steps regardless of input lengths.

The [score tally](../examples/library/tally.v) passes a returned threshold into a second function and preserves a trailing match identifier. [Tests](../tests/word_flow.py) cover exact funding, skipped branches, mixed arguments, overflow and initialized length versus capacity. Both examples are closed pools. Packaging this coordination as a reusable library function remains open.

## Milestone 3 results

The [shortlist interface](../examples/library/shortlist.vlib) binds the insertion and heap selectors under a common quadratic grant. The [client](../examples/library/shortlist.v) forces a refusal, releases space and retries without drawing new fuel. [Tests](../tests/shortlist.py) switch just the provider import. Both runs require 3,408 steps, eight cells and three frames. Both reject a one-step shortfall, two frames, an uncapped provider or a refusal bound of two. A weaker refusal guarantee of four is valid for both implementations but leaves the client one step short on retry.

| Provider | First refusal refund | Successful body charges | Total pool work | Final free credit |
| --- | --- | --- | --- | --- |
| Insertion | 1,688 | 148 and 148 | 322 | 3,086 |
| Heap | 1,688 | 178 and 191 | 395 | 3,013 |

[Substitution](../V/Substitution.lean) proves the same receipt for any checked implementation at a given input shape. This covers credit, frames, allocation, refusal and the storage footprint. Refusal also returns the unchanged owner. The checker still evaluates closed calls. A client relying on particular values or an exact initialized length needs stronger postconditions. A logarithmic grant can be checked separately against the heap.

The [leaderboard](../examples/library/scores.v) puts the growth decision in one ordinary function shared by live and batch scores. The [visit proof](../V/Visit.lean) relates prepared and standalone execution. The [traversal](../V/Batch.lean) takes a per-visit proof, independent of the source form. [Heap and telemetry tests](../tests/visits.py) exercise both forms, preloaded buffers, refusal before mutation and a constant two-step zero exit.

## Milestone 2 results

[Checked addresses](../V/IndexProof.lean) use exact natural arithmetic over a fixed length. A [counted loop](../V/IndexLoop.lean) supplies its own invariant and decreasing measure. In [capture reversal and pair coding](../examples/library/indexed.vlib), each loop needs zero author hints. Lean [proves reversal](../V/ReverseProof.lean) for the compiled syntax tree at every length. [Executable tests](../Workloads/Indexed.lean) cover parsing, both call modes, word wraparound, invalid addresses and refusal before edits.

[Spare-slot pricing](../Workloads/Spare.lean) removes a possible copy from each prepared visit. A simple append batch now has a linear direct bound of `6*n + 2`. Explicit direct contracts retain their padding. A preallocated sorted insertion still scans the destination. Its [47-word example](Guide.md#quote-a-call-before-executing-it) now reserves exactly the 46,955 body steps it spends when inserting into an empty destination.

[Heap repair and membership lookup](../examples/library/descent.vlib) now use a [logarithmic descent](Resources.md#descending-through-an-array). A successful index test supplies a checked successor. The checker proves progress and derives a bound from the most expensive branch without author hints. [Tests](../Workloads/Descent.lean) cover missing children, illegal advances, ordering and membership around powers of two. The [independent review](Review.md) also led to reproducible loop pricing, smaller batch memory use and a proved closed form for logarithmic visits.

The [heap library](../examples/library/heap.vlib) continues after `push` at the new length, so it can repair the last leaf with the same checked upward walk that sums tree labels. This approach needs no uninitialized leaf or public index conversion. It spends the reserved slot before exposing the new index. An alternative that moves words before appending would have to represent the missing leaf and the displaced value across the traversal.

A [shrinking prefix](Resources.md#shrinking-prefixes) protects the sorted suffix during extraction. A [final pass](Resources.md#a-final-pass-after-a-batch) runs only after a successful batch. [Tests](../Workloads/Heap.lean) cover smaller windows, failure, early exits, grants and both call modes. The [ascent suite](../Workloads/Ascent.lean) checks progress, word wrapping, partial levels, allocation refusal and both heap orders.

The [selection theorem](../V/SelectionBound.lean) bounds a guarded capped plan with a final pass. For the linked heap selectors the bound gives `O(1 + n log(1+r))` with `r = min(n,k)`. The [full derivation](../trials/02-heapq/README.md#deriving-the-bounds) includes the two clients. All 205 outputs match and both selectors pass all exact-space probes. For 128 ascending inputs, selecting all words fell from 140,228 to 37,480 steps. Selecting one rose from 3,957 to 4,473. Both implementations remain available. Heap ordering is checked against reference results and remains an open functional proof.

## Milestone 1 results

[Selection](../examples/library/selection.vlib) and [telemetry](../examples/library/telemetry.vlib) use the same [length branch](Resources.md#calling-different-helpers-below-and-at-a-limit). A single read-only loop can select between two calls on the destination. The full branch must preserve length. If both helpers are fixed, no reservation is needed. The stable limit is an outer word argument. The linker checks both arms including their callees.

The [kernel](../V/BatchKernel.lean) permits at most `min(m, max(0, k-d))` new words for entry length `d`, limit `k` and `m` visits. An initially longer destination stays that long. The [pricing proof](../V/BoundedVisits.lean) charges all visits, including those after saturation. A padded step budget keeps the same growth bound. The public result describes resource use. Functional correctness of selection is checked against reference outputs.

### Baseline and acceptance checks

Run `python3 tests/selection_baseline.py --require-tight`. The grid checks 17 size and count pairs, two selectors and two budgets. It also runs eight edge cases covering late replacement, zero, one cell short and the maximum word count argument. Both selectors previously refused the following cases with exactly the result space. Every constrained call now succeeds, and all 34 generous calls stay within the result space.

| Input length | Requested count | Old capacity | New capacity | Old work | New work |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 1 | 8 | 1 | 247 | 237 |
| 8 | 3 | 8 | 3 | 478 | 428 |
| 128 | 1 | 128 | 1 | 4,207 | 3,957 |
| 128 | 3 | 128 | 3 | 9,478 | 8,228 |

The exact-space target on fresh outputs is stricter than the original asymptotic storage requirement. Direct selectors now use three frames instead of two. The [telemetry trace](../examples/library/telemetry.out) separately exercises a nonempty allocation, atomic refusal, retry and editing without free cells. [Regression tests](../Workloads/Bounded.lean) check quotation, both call modes, and invalid programs.

## Research that supports the milestones

- **Invariants.** Counted loops and walks currently provide their own measures. Explore a loop-level invariant or decreasing measure for more general access. Prove initialization, preservation, termination and the resource bound. Exercise the rule with heap maintenance and a separate algorithm such as in-place reversal. Count annotations per function and loop.
- **Algorithm cost.** For selectors with `r = min(k,n)`, require work `O(1 + n log(1+r))` and additional storage `O(1+r)`. The two-input client must also pay for intermediate shortlists and the merge. Preserve the constant-time zero case. Derive bounds from the loops and use scaling probes to look for mistakes. Samples alone cannot establish asymptotic claims.
- **Substitution.** Start with refusal preserving contents, capacity and ownership, then explore callbacks with resource summaries. Distinguish public contracts from optimizations that inspect linked bodies. Test a client that retries after refusal and a deliberately invalid implementation that writes first.
- **Compiler and proofs.** Establish common observable behavior for direct and inline array calls, including failure states. Compare the costs separately. Extend target search only with candidates that preserve these observations. Keep the [register lowering proof](../V/Lowering.lean) as the reference and track [checker memory](Resources.md#checker-memory) as programs grow.
- **Scheduling.** A slot, a grant and a guarantee of service are distinct. Keep the abstract step model for now. Physical deadlines and parallel progress need their own scheduler and machine assumptions.

## Integration and experiments

Run these from the repository root for changes to the shared semantics.

```sh
lake build
lake test
python3 tests/selection_baseline.py --require-tight
python3 tests/selection_baseline.py --heap
bash tests/replay.sh
```

Keep the [evaluation protocol](Evaluation.md) and sealed first attempts intact. If an intentional improvement changes a replay, review the difference and retain the old measurements alongside the new ones. Record the source, resource model, proof coverage, test results, and remaining gaps at each milestone. See [Research](Research.md) for background and [Ownership](Ownership.md) for the current proof language.
