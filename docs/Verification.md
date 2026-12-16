# What does V prove?

Start with the object a theorem quantifies over. A proof for every input to one library still fixes its source. A successful pool check concerns one linked program with its chosen inputs and limits. Both measure V's abstract machine.

## Trace a word call through the core

The [scoring library](../examples/word-core/score.vlib) sums at most ten decimal digits and clamps the result to 15. Run `.lake/build/bin/v trace examples/word-core/client.v`. The pair scores 20. The scan writes `[0, 5, 15]` and spends 202 of 414 reserved steps. Dispatch costs one more.

1. [WordCore.lower](../V/WordCore.lean) turns expressions, private state, assignments, branches, bounded loops and returns into [typed core programs](../V/Core.lean). Sequential composition passes the first output to the next operation. A fork evaluates both operands on the same input. Branches choose one arm. Calls carry the earlier helper's interpretation. [PathControl](../V/PathControl.lean) shares the reachability and continuation rules with tree walks and ordinary and amortized array visits.
2. `Core.Program.eval` interprets that syntax without a budget or receipts. Its loop adds work on return from recursion. The executable uses the [shared scan accumulator](../V/Scan.lean). `Core.Code.agrees` identifies both the value and the actual work for every input. `Core.Code.paid` transfers the static ceiling to the interpreter.
3. [WordEnv.compile](../V/WordLink.lean) retains that agreement in `WordCode.adequate` and proves the public ceiling in `WordCode.within`. `WordEnv.guarantees` transfers both declared bounds to the interpreter. An [owning caller](../V/LinearCount.lean) can use the bound to price a reservation. [Substitution](../V/Replacement.lean) checks the published promise, even if the candidate privately computes a tighter range.

The core interpreter shares primitives and charges with the executable. A wrong price attached during lowering could affect both. The [source interpreter](../V/WordProgram.lean) checks this earlier boundary separately.

### From a word declaration to an execution

[WordSource.runFunction](../V/WordProgramProof.lean) takes a parsed declaration, a word environment and arguments. It evaluates initializers in order, follows the chosen branches and returns the final value and actual work. Each repeat starts with two ticks. Its counter advances or stops with the edited frame. An inner break returns to the outer visit. The interpreter reads statement syntax directly and has no access to the lowered body, its bounds or its receipts.

- [SourceOps](../V/SourceOps.lean) uses unsigned 32-bit vectors for arithmetic, comparisons and selection. The implementation uses finite natural numbers. The equivalence proofs cover wraparound and both zero-divisor cases.
- `WordSource.lower_adequate` relates every successful lowering to this evaluation on all argument vectors. The proof tracks both the return from a nested block and the case where the block falls through to its continuation.
- `WordSource.compile_adequate` starts from success of the actual word linker. `WordSource.guarantees` then transfers the declared step limit, result ceiling and exact formula to the source execution. A missing binding, absent return or unsupported operation cannot cause this execution to fail.

The source evaluator shares parsing, call resolution, and the earlier callee’s reference interpreter with the compiler. It checks the caller’s argument evaluation and the charge of the call at its use site. The [executable checks](../TestSuite/Core.lean) independently count nested breaks and [decimal digit visits](../tests/word_core.py). Ownership and full pools still lack an independent general source interpreter.

## Count a loop independently

```v
fn prefixSum(mut array buf, word total, word x) steps infer {
  for i in 0 .. len(buf) {
    load buf[i] into x;
    set total = total + x;
    store buf[i] total;
  }
}
```

For an initial total of 1 and input `[2, 4]`, the writes are 3 and 7. The final value of `x` is 4. On an empty array both registers keep their initial values.

[Counted.interpret](../V/CountedSemantics.lean) folds over a list of cursor positions. It computes the step count separately from the list traversal. The reference update reads a vector element and adds it modulo the word radix. It uses no compiled actions or timed receipts.

Each load costs two steps, each assignment four and each store three. A successful test and an advance bring that to eleven per word. Setup costs two and the last test costs one, giving **exactly `11*n + 3`** for this scan. The CLI reports an upper bound.

- `Counted.adequate` relates the forward pass in [Block.scan](../V/IndexLoop.lean) to the list fold for any fixed-price body whose state change and charge agree at every cursor.
- `PrefixSum.exact_scan` discharges both premises for the three statements above through `compileIndexed`, for every length, buffer and initial register pair. The [parser test](../TestSuite/Parsing.lean) checks this snippet against the Lean declaration.

For **variable-price bodies**, `Counted.compiled_scan` relates every successful [counted block compilation](../V/IndexChecker.lean) to a fold over the cursor list. Each [instruction model](../V/IndexModel.lean) uses the resolved address and price and evaluates word programs through the core interpreter. The theorem covers state, actual work and the public rate bound. The [scoring test](../TestSuite/Core.lean) runs both interpreters on an array whose elements take different numbers of visits. This comparison assumes address resolution and begins at the indexed block. It excludes surrounding calls, other traversal forms and machine instructions.

### What all bounded scans share

[Scan.run_fold](../V/Scan.lean) compares the cursor engine with a list of positions for any limit, direction and stopping condition. A reverse scan reverses the full list before taking the requested prefix. Once the state signals an exit, later positions have no effect. The executable allocates no cursor list. This theorem uses the same visit function on both sides.

- [Core.Model.visits_scan](../V/Core.lean) compares repeated execution with a recursive model that adds charges on return. Word loops supply the local agreement proof from their compiled body. For ordinary and amortized array repeats, [Path.scan_model](../V/CountedSemantics.lean) gives the same conclusion about final state and work **provided** a model agrees on each visit’s edits, decision and work.
- [Block.scoped_eq and Block.scoped_rate](../V/CountedSemantics.lean) embed a resolved straight-line block as a scoped visit with an implicit advance. For every destination and initial frame the two scans produce identical state and work. The scoped scan uses zero extra frames and has the same polynomial price at the same size. This starts after address resolution. [Differential tests](../tests/counted_paths.py) also exercise both compiler paths by adding an explicit `next;` to generated source and comparing the full traces.
- [Scan.work_le](../V/Scan.lean) lifts a local inequality through early termination. Ordinary visits count work. [Amortized visits](../V/VisitAmortization.lean) count work plus the remaining potential, releasing the final reserve on a break. [Path.counted_paid](../V/CountedPath.lean) bounds the actual range and `Cost.group_paid` lifts that charge into the public polynomial.

Independent source equality for array loops below covers straight-line counted blocks only. Tests separately predict data, index events and charges for representative branching and nested programs.

### Compare the compiler with linked source

[WordSource.eval](../V/WordSource.lean) reads the expression tree directly. It looks up slots in a named frame, evaluates every argument and both alternatives of `select`, and asks each resolved callee’s reference interpreter for its result and actual steps. It builds no core program or timed receipt. `WordSource.adequate` proves two equalities for every successful `WordCore.expression` compilation. The core ceiling equals the syntactic price. The value and actual charge agree with source evaluation on every argument vector. The proof also covers the special elaboration of division by a positive literal.

[ScanSource.eval](../V/ScanSource.lean) runs the linked instructions in order. It checks natural addresses against the concrete vector, reads the current contents after each mutation and counts setup, loop control and the final failed test. A missing word, invalid address or unsupported instruction can produce no result. **Successful compilation rules this out for every input length.** `ScanSource.adequate` proves that `compileIndexed` gives the source instruction price and that the scan agrees with source evaluation on the complete buffer, all registers and actual work. This includes empty inputs, incomplete groups at the end, overlapping accesses and variable-price calls. No per-instruction agreement hypothesis remains.

[AddressMachine](../V/AddressMachine.lean) emits a postfix instruction sequence and uses its length as the address price. Its evaluator checks the final position against the vector length. `push` proves the stack effect for an arbitrary initial stack and remaining program. `price_eq` identifies the instruction count with the compiler’s price. `resolve` proves that a successfully compiled address reaches the same in-bounds position at every live cursor.

The source evaluator starts with linked syntax. It shares the assignment and load destination resolver, vector operations and the earlier callee’s interpreter. It treats cursor and array names as resolved. Parsing, visibility, the choice of physical machine charges and other traversal forms remain outside this comparison.

## Check both passes over a read-only input

[Stream.Block](../V/StreamBlock.lean) models assignment, emission, sequence and conditional execution on a resolved frame. Its reference evaluator stores a plain array and counters. It computes capacity, temporary overlap, planning work and writing work without calling the buffer edit or the compiled step.

- `Block.scan_adequate` equates the result of a compiled scan with a fold of the reference operations over any input list. This includes the private frame, destination data and both charges.
- `Block.forecast_adequate` relates the dry pass to the same model, projected onto the frame, length, capacity, peak and planning charge.

These theorems start after name resolution. They share the timed evaluators of word expressions and guards. They cover the read-only loop body, leaving surrounding setup, admission and exit handling to the existing stream proofs. [The CLI tests](../tests/core_language.py) cover both sufficient and insufficient storage.

## Check a word result as well as its price

A timer should count down to zero and stay there. Removing its guard makes the worst case cheaper and breaks that promise.

```v
fn remaining(word t) returns word steps infer {
  if t == 0 { return 0; }
  return t - 1;
}
```

[Timer.receipt](../V/WordPostcondition.lean) starts from a Lean declaration and runs the word compiler. For every word, the result agrees with subtraction on natural numbers. The immediate test costs one step. Returning zero costs another two. Reading the argument, reading one, subtracting and returning costs another four on the other path. Argument evaluation by the caller is separate.

[WordReplacement.Satisfies](../V/WordPostcondition.lean) lets a Lean client state a predicate on the arguments and result. Its `call` theorem combines that predicate with the existing resource bound, including argument evaluation. `Timer.satisfies` proves the timer promise. `Timer.control` proves the checker admits the unguarded version at four steps against five, even though it returns 4294967295 at zero. The [CLI regression](../tests/reference.py) checks both implementations at the boundaries.

The control above has no exact promise. The [source-level timer](../examples/exact-words/reference.vlib) publishes `ensures result == select(x, x - 1, 0)`. Removing the guard from the [cheaper implementation](../examples/exact-words/compact.vlib) now fails at zero.

### How an exact formula reaches a client

1. [WordContract.declared](../V/WordContract.lean) resolves names in the declaration’s parameter list. Each argument index carries a proof that it fits the arity. [WordTerm.eval_subst](../V/WordTerm.lean) relates substitution to evaluation on a new argument vector. A caller uses the callee’s published formula and proof.
2. [Forward.explain](../V/WordForward.lean) interprets resolved statements over a vector of symbolic values. Each block proves agreement for every argument vector and every continuation. A join selects the latest values, the exit bit and the return or visit result. The loop invariant keeps writes before a break and masks later edits on that path. [WordSource.lower_adequate](../V/WordLowering.lean) connects this proof to the actual lowered program.
3. [Normalization](../V/WordNormalize.lean) simplifies constants and conditional tests. [WordTerm.same_sound](../V/WordAffine.lean) compares sparse polynomials over the finite word ring. Sorting factors preserves their product by permutation. Insertion adds coefficients and drops zeros. The accumulated product proof uses distributivity, and division and remainder remain opaque factors unless a separate simplification applies. The bound on each expansion controls proof search. When a suffix computes with a merged slot, `WordTerm.agrees` can also split on a guard in either expression. On each branch it substitutes the known choice in the other expression before comparing the results. [WordEnv.exact_result](../V/WordLink.lean) identifies the resolved formula’s value with the reference interpreter’s result. This proof shares primitive arithmetic with the implementation and starts from the parsed declaration.
4. [WordReplacement.same_result](../V/Replacement.lean) gives equality of the two implementations on every common argument vector. [WordReplacement.transfer](../V/WordPostcondition.lean) transports any client predicate proved for the reference. Applying `Satisfies.call` also bounds the replacement’s actual work by the reference price plus the argument budget.

The [CLI tests](../tests/word_exact.py) independently derive coefficients of generated recurrences and exercise imported calls and faulty providers. A failed proof may report inputs that distinguish the two expressions. The diagnostic probes never establish equality. These results cover pure word calls. They give no equivalence theorem for a whole linked pool, array contents or owning exits.

### A compiled array caller

Run `.lake/build/bin/v trace examples/exact-words/countdown.v`. The [caller](../examples/exact-words/countdown.v) loads each word, calls the countdown helper, then stores the result in the same slot. It turns `[0, 1, 4294967295]` into `[0, 0, 4294967294]`.

[ExactMap.map_scan](../V/ExactMap.lean) starts with this resolved instruction pattern and **any unary word helper**. It runs the indexed compiler and proves that the final data vector equals a pointwise map over the original vector. The induction tracks the unvisited suffix. A write at the cursor leaves every later input intact. `ExactMap.replace` uses an exact reference promise and a checked replacement to prove equal output vectors and a bound on the candidate's work at the reference rate, for every length and initial register.

For a helper priced at `p`, the reserved scan cost is `3 + n*(7 + p)`. The seven steps cover load, argument read, store, successful test and advance. The eager reference uses 45 steps for three elements. The guarded replacement reserves 39 and spends 37 because zero returns early. Dispatch adds one step outside the theorem. This proof fixes the loop shape and begins after linking. It does not cover an arbitrary array program or the pool ledger.

### Relink a sequence of scans

[The running cursor example](../examples/exact-words/scan.vlib) reverses complete pairs of positions, then updates a register using nested word calls. After the second scan, the function returns the final register. A proof about a single store would miss this dependency.

1. [Relink.verify](../V/Relink.lean) visits calls throughout each affected expression. It checks the closed helper already bound at that site against the proposed word with the same name. Both must publish matching exact contracts. The proof uses the ordinary `WordEnv.resolve` to identify the replacement expression. When the original expression compiles, so does the replacement, with equal data and a ceiling no higher.
2. [Relink.checkScan](../V/RelinkScan.lean) composes the argument across instructions and visits. `Actions.scan` proves equality of the entire resulting state, even with different accumulated work. `Actions.paid` bounds the replacement using the original per-word rate. `Scan.source` gives a single output state for both linked source evaluations, with a distinct step count for each.
3. [Rebound.sound](../V/ScanControl.lean) carries equality through a block for either loop pricing rule and both spare-slot states. The proof relates continuations only when their compilation succeeds. This matters when both arms return and the unused suffix would fail the missing-return check. The source relation visits both branches and every counted scan. It cannot skip a changed helper just because an earlier call or a different loop intervenes.
4. [Rebound.program](../V/ScanProgram.lean) handles entry guards, reservation, and delegation to fixed or fallible helpers. A successful resize can change the live length before the next scan. Refusal bypasses it. [Client.receipt](../V/ScanClient.lean) reinstates the same local initialization and compares the actual exit, result word, whole buffer including capacity, temporary cells and peak frames for every input and available space. It checks both price polynomials and the resulting preflight price. A particular input can spend more after relinking.

For the five words in [scan.v](../examples/exact-words/scan.v), both links return 17 and leave `[14, 8, 8, 0, 17]`. The [tests](../tests/scan_relink.py) independently calculate charges, refunds and data, replace one helper at a time in nested branches, and exercise refusal, spare capacity and growth after a delegated call.

The comparison uses the ordinary program compiler’s first-visit estimate for both bodies before any public padding or alternative price search. It changes word calls inside straight-line counted loops in the named routine. A scoped counted loop anywhere in the body prevents certification. A global change of imports can also affect local initializers, other scans in callees and statements outside those loops. Read the [command scope](Modularity.md#checking-word-replacements-inside-array-code) before applying a result to a library.

### From a fixed scan to an owner

[Client.fixed](../V/ScanClient.lean) recovers a fixed replacement when the reference is fixed. [Tails.loan](../V/OwnerRelink.lean) uses a common price covering the original length bound and passes both the returned word and the edited array to the owning code. `Tails.discard` covers a caller that drops the result. `Tails.into` covers a caller that binds the word and executes an arbitrary continuation with a proved storage requirement. Reusing a tighter argument-dependent quote would need additional evidence.

`Linear.Code.Preserves` strengthens resource portability with equality of the full typed output. It composes through sequencing, exit handlers, either side of an owned pair, argument passing and dispatch. The proof first compares the outputs with all funding requests allowed. Readiness then gives the same receipts under a gate funding the original estimate. [Pool.State.same_call](../V/OwnerRelink.lean) uses the actual preflight gate for a resolved input pattern. The two receipts may charge differently. This result requires the relation on the two compiled bodies. An arbitrary pair of resource-compatible owners need not satisfy it.

### Compare two closed pools

[Pool.compareClosed](../V/PoolComparison.lean) prepares two closed, linked plans and checks their chronological observations. Each event includes the action and handles, full flag, branch or return word, unbound scalar results, and the live store. Capturing the store at each step catches a difference that a later overwrite or drop would hide. `ownerValue_injective` proves that equal projections of two owners of the same port imply equality of the owners. It visits only the active branch, including private pending data, cursor position and saved words. Jobs expose the entry name, arguments and fuel. Their code can differ.

`Comparison.sound` ties the observations to both executions and proves the work bound and ledger balance separately for each one. This is evidence for the supplied runs only. It uses the existing plan and settlement semantics. It cannot establish source-level equivalence, compare arbitrary hidden code or prove that different pool inputs produce equal behavior. The [worked comparison](Modularity.md#compare-two-closed-executions) shows a resource-compatible error.

### Meter owner and pool operations independently

[ReservationSemantics](../V/ReservationSemantics.lean) describes a buffer by its data, capacity and optional pending width. `reserve_adequate` compares compiled reserve with a rule on these values for every buffer, resolved count operand, frame, space allowance and gate. Both sides use the same operand read and gate. An unfunded gate returns an error. A funded request either opens an obligation or returns the original buffer and the refusal refund. The theorem compares need, give, work, peak, frames and deferred savings. `fill_adequate` and `cancel_adequate` compare the closing operations with append and release rules. The proof reads the pending data and width directly, independently of both closing operations. `held_adequate` checks that the obligation holds its width plus one credit.

`Implements.seq` proves agreement through sequencing, including the free space and credit available to the continuation. The model computes both directly, withholding any extra savings until settlement. `attempt` connects reserve to a charged match with separate ready and refused continuations. `Implements.call` covers argument passing and the dispatch frame for a direct call. These rules apply to resolved `Linear.Code` on one buffer.

[Source.library_adequate](../V/ReservationLibrary.lean) starts with a successful `Linear.compile` and the resolved input types. It applies to libraries where each input is an array, a pending obligation or a reservation result. The [fragment](../V/ReservationBlocks.lean) allows arbitrary sequences of reserve, fill, cancel, two-arm reservation matches in either order, single-tick word tests and calls to earlier helpers. A word test can use a parameter or literal directly or compare it with zero for equality or inequality in either order. Both ordinary and contract calls can pass a pending obligation or the whole reservation result. There is no restriction on the number of requests. All declarations in the table must belong to this fragment.

[Local expressions](../V/LinearCountProof.lean) include words, arithmetic, comparisons, selections, minima and `len(self)`. The model evaluates the expression on the incoming array, checks the binding charge and passes the result to the suffix. Counts retain natural precision through minima and positive literal division. The proof covers explicit locals and the temporaries introduced by the parser for computed operands. Word helper invocations are outside this expression fragment.

A [fixed loan](../V/ReservationInputs.lean) can edit the current array and discard the helper result. The source restriction checks the linked array table for a fixed-length helper. The model reads the helper's two price bounds, checks the smaller applicable allowance plus dispatch and argument costs, and uses the linked array body for its edit and actual work. The owner rule computes the refund and preserves capacity. This boundary assumes the supplied array implementation. It does not verify the array compiler, growing loans or delivery of a returned word. The [stamp test](../tests/core_language.py) edits 10 to 23 before trying to append three words. With five pool cells the edit survives a refusal. With six the result is `[23, 1, 1, 1]`.

The proof recovers the source declarations in order, including unused ones. [Successful declaration checking](../V/DeclarationSoundness.lean) entails a successful fold with no skipped entries. [Block elaboration](../V/ReservationChecking.lean) connects the tag lookup, payload types, two continuations, call arguments and any price changes to the source rules. Each declaration has **one** source meaning. A second derivation must yield the same model because declaration names are unique. For every buffer state, argument vector, free-space allowance and gate, the compiled entry agrees with that model, including dispatch, frames, refunds and failures. The proof shares operand resolution with the checker. It starts after parsing and import resolution. It does not prove that an arbitrary client has enough funding for a replacement provider.

[Two concrete declarations](../V/ReservationSource.lean) additionally prove acceptance and give explicit models for fill and cancellation. [The differential tests](../tests/owner_machine.py) exercise nested retries when a larger allocation fails and a smaller one can still fit. They distinguish the frames on an executed path from the full allowance needed at pool admission.

[Plan.reservation_binding](../V/ReservationBinding.lean) connects that source meaning to **one pool call**. It assumes a checked input pattern, fresh destinations, successful argument reads and a resolved function in the compiled library. The model uses the pool's preflight check, including the credits reserved for argument reads and the frame bound selected by the compiled body. It predicts the same result or gate error as the checked call. Success is equivalent to `OwnerBinding.Admitted`.

[Meaning.gated](../V/ReservationAdmission.lean) proves that the charged entry can succeed only if the gate accepted the reported need. [OwnerBinding.of_receipt](../V/FundedBinding.lean) uses that funding to prove that appending the call installs the predicted output, preserves the other live handles and accounts for the frame peak, free credit, settled work and deferred savings. The caller need not fund the full published grant. A funded request can still return `refused` when there is too little space.

In the [guarded test](../tests/owner_machine.py), the pool creates an array, pushes 41, calls `write` and drops the result. `write` reserves three slots. If they fit, `finish` fills them with 23 for a nonzero flag or cancels for zero. Then `write` tries to reserve two slots for 29. The helper publishes a grant of 100. Calling it directly or through its contract gives the same measurements.

| Flag | Pool cells | Call need | Spent | Returned | Minimum pool draw | Array before drop |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 0 | 6 | 12 | 12 | 0 | 16 | `[41, 29, 29]` |
| 4294967295 | 6 | 18 | 13 | 5 | 21 | `[41, 23, 23, 23]` |
| 4294967295 | 13 | 19 | 19 | 0 | 23 | `[41, 23, 23, 23, 29, 29]` |

Cancelling leaves enough capacity for the second request. After a fill, growing the array requires 13 cells while the old and new storage overlap. With six cells, the pool must fund the 18-step request before the refusal returns five credits. The test also checks the first failing operation and the exact credit shortfall with one less step than the minimum draw.

The [amortized bounds](../V/LinearPotential.lean) also cover products, tag routing and calls between eligible compiled bodies. `Estimate.valid` quantifies over successful gated receipts, including funded refusals. It bounds the request, net debit, additional cells and growth with the [potential invariant](CoreLanguage.md#the-invariant-behind-the-grant). [Estimate.same_run](../V/LinearPotentialPrice.lean) proves that repricing preserves the result of the gated execution, including failures. The existing readiness proof then transfers to the new code. A structural [routing proof](../V/LinearRouting.lean) preserves potential across a permutation or a side match. `Function.alternative_ok` covers the second printed grant for every successful charged execution. These are resource and preservation results. An arbitrary owning program still needs a separate proof of its intended data transformations.

[Interface.Conforms](../V/LinearContract.lean) requires a separate proof of the amortized relation on the charged body whenever the provider publishes it. [Interface.linkEstimate_budget](../V/LinearAmortized.lean) identifies exactly what crosses the boundary after argument substitution. [Replacement.check_contract](../V/ReplacementProgress.lean) gives equal flows and equal optional amortized pairs, with a sufficient progress allowance. `Elaborated.Refines.pricedSeq` preserves this relation under the sequence rule used during elaboration. `Refines.checkAmortized` preserves a successful wrapper declaration. The result covers these typed compositions with fixed ports. The [provider swap](Modularity.md#repeating-a-call-through-a-contract) exercises parsing and relinking independently.

For a change of representation, [Opaque.Comparison](../V/OpaqueReplacement.lean) carries two implementations of one named signature. Only the word arities are identified. Each implementation proves its own port resolution, price bounds, measure projections and conformance. [Implements.funded](../V/OpaqueContract.lean) proves that the public grant and space premises suffice for a receipt satisfying the caps and the locally interpreted public flow. `Implements.amortized` gives the declared potential relation on the selected body. `Implements.measure` gives the numerical inequality on the corresponding exit.

`Implements.retry` composes an issue and a release in the same type environment. Its premises identify the two claims with the same local projection, supply a covered issue receipt with the ticket observation, and fund the release. It derives that the original word-sized reservation will fit at any free-space allowance. The proof uses [reserve_at_any_space_iff](../V/OwnerObservations.lean) and handles clipping to the word range. The [source tests](../tests/opaque.py) check name selection, private imports, projection changes and rebuilt clients. There is no general theorem transporting a compiled continuation or a live ticket to a different representation.

[Scenario.quote_adequate](../V/PoolSemantics.lean) projects a successful quote onto a rule for draw, release, burn, array creation, move, literal push into a buffer or buffer drop. The rules specify which assets each handle holds, absolute storage and slot counts, temporary overlap and transfer charges. They ignore store order. For any transfer, `Scenario.admission` proves that admission succeeds exactly when the host, liquid credit, cell, slot and frame limits permit the projected request. [Scenario.check_adequate](../V/PoolSemantics.lean) starts with successful `Pool.check` and a syntax restriction to those seven operations. It derives the intermediate holdings and funded requests by induction over the admitted program. The resulting ledger has no live handles, cells or task slots and conserves the initial steps. The theorem starts at the pool AST. Parsing, failed checks, calls, word cells and branches remain outside this result.

The [reference interpreter](../tests/owner_machine.py) takes generated statement trees. It executes a tree on mutable lists before printing the same tree as V and invoking the CLI. Its owner subset includes nested linked calls, named focus, reservations, wrapping, matching, fill, cancellation and pair permutations. It counts dispatches and live call frames. A pending owner can cross pool operations while another pair competes for storage. The pool subset includes array creation, push, owner calls, release, draw, burn and drop.

The interpreter counts the work already done, credits held in live buffers, host balance and burned credits. Just before a gate it adds the full request and records the maximum. That maximum predicts the minimum first draw for these schedules. A failed reservation still requests copying credits. A cancellation spends the private closing credit and returns unused writes only after dispatch and matching. Resizing counts the old and new allocations at the same time.

- [Receipt.demand_seq](../V/OwnerObservations.lean) proves that the maximum step and cell demands of successive actions equal the composite demand for every pair of owner receipts. `reserve_demand` proves the primitive formula for all lengths, counts and free space.
- [State.admit_iff](../V/Pool.lean) characterizes admission of any quoted transfer using absolute usage, including checks on the host, cells, slots and frames. Billed work includes savings unavailable until settlement. In the generated subset no such savings are deferred.
- The test compares every ledger row, each owner call's grant and settlement, observable arrays, the cell peak and the first limiting gate. It reruns with one credit less and checks which operation rejects. The Lean theorems do not prove agreement with the Python interpreter or validate the parser. The interpreter covers a subset and provides differential evidence on generated programs.

## Audit one replacement

Read the [short V client](Modularity.md#when-the-replacement-takes-a-different-exit) alongside its [Lean declarations](../V/LinkedExit.lean). `submit` saves a sample and calls `prepare` through a contract. The provider consumes the saved cell and requests room for one or two words. The client fills the reservation on success and keeps the array on refusal.

**Predict the resource outcome first.** For either provider, a well-formed binding needs at most the input capacity plus 14 steps, plus argument reads. One free cell and two frames suffice. [`settled`](../V/LinkedExit.lean) proves admission under those premises for every input array and word. The file defines the two source trees in Lean, runs the linker and checks the replacement. It fixes the client and both providers.

**Now predict the data.** Start with a zero-capacity array in a two-cell pool. The header uses one cell. Releasing the saved sample makes one cell available again. Only the smaller request fits. The theorems `different_exits` and `different_results` check this particular run with sample 7.

| Requested words | Exit | Installed words | Call need | Spent | Returned |
| ---: | --- | --- | ---: | ---: | ---: |
| 1 | ready | `[7]` | 9 | 9 | 0 |
| 2 | refused | `[]` | 9 | 8 | 1 |

The literal argument costs zero to read. Each linked call takes 9 of the 14 credits in the sufficient grant. Check that `spent + returned = 9` in both rows. The contract allows both results. A later client branch that depends on the contents needs its own proof.

**Pay for the last drop.** Set aside a fifteenth credit before the call. [`LinkedExit.cleanup`](../V/FundedCleanup.lean) proves that either link can install and then drop the output. This leaves exactly the unrelated live handles from before the call. In this example there are none. The drop spends one step even if the returned array is empty.

## Check a client with a retry

The [sample log](../examples/sample-log/README.md) uses a library-defined exit type. Its wrapper retries a smaller request after `Full`. The [Lean source trees](../V/SampleLog.lean) describe the two providers and the same wrapper. The [loader test](../TestSuite/SampleLog.lean) compares the declarations to the loaded files after normalizing paths and locations. A change to the syntax in the files can invalidate that comparison.

One numerical calculation pays for both links. Here `u.Refines v` means both versions have the same static resource flow and the second needs no larger free-space allowance. Their actual exits, words and refunds may differ.

1. `SampleLog.transfer` takes **any two bodies conforming to the specific interface** `SampleLog.common`. Each call sees just that interface. [Composition](../V/ReplacementProgress.lean) carries their resource guarantees through the initial focus block and both arms of the match, each with its own focus block. A direct attempt to reduce the whole flow equality exhausted 600,000 heartbeats. Proving each call separately avoids that reduction.
2. `SampleLog.checked` extracts the body and conformance proof from each linked provider and checks the exact interface, including the `Full` caps and progress. `SampleLog.compiled` identifies each linked wrapper with the composition in step 1. This discharges the refinement premise of `Plan.settle_links_cleanup` for this client. Other source clients need their own connection to the composition rules.
3. For a pair occupying four cells, `SampleLog.allowance` computes **29 steps, 14 free cells and two frames** on the direct link alone. `SampleLog.cleanup` uses that allowance and two more steps at a valid binding to fund the call and both drops on either link. The call has no word arguments and binds the pair to `(log, scratch)`. Linking uses the declarations from a 12-cell example. The theorem takes a separate pool prefix and its space premise requires at least 18 cells here. The six setup steps are outside the theorem. The [executable checks](../tests/sample_log_demo.py) cover setup, exact data, tight draws and a retry at nine total cells, below the theorem's sufficient space.

The ordered [type environment](../V/LinearTypes.lean) lets the kernel reduce lookups of `SampleAppend` during linking. File loading and path normalization remain executable checks.

## Follow a call inside a visit

In [shipping](Interactions.md#count-a-call-that-runs-and-one-that-is-skipped) the caller checks a position, lends the array to `takeBoxes` and uses the same position for a load after the call. Why is the load still safe?

1. [`Tail.FixedCall.run`](../V/Borrow.lean) accepts a fixed tail with no append permission. The receipt includes equalities for initialized length and capacity. It records the actual work and child frame peak, bounded by the call price and depth. Arguments use the original word frame. A returned word can be written into one caller slot.
2. [`Indexed.Scan.call` and `Path.call_rejoin`](../V/IndexCall.lean) put the returned data back in a vector of exactly the original length. The caller resumes in the same scope, including any outer checked positions. A helper therefore sees an ordinary array and words while the caller keeps the evidence for its addresses. The [name resolution proof](../V/LibraryNames.lean) covers helper names in nested paths.
3. [`Path.call_inline`](../V/IndexCallRefinement.lean) fixes a reached call, its helper and continuation. Replacing a dispatch charge of one by zero saves one step with identical final state and loop decision and no higher observed frame peak. `Path.call_refines` also allows replacing the helper, **provided** the replacement already satisfies `Tail.Refines`. That premise requires agreement on returned values and arrays. A price comparison by itself cannot supply it.

**Check the frame count.** [A pass](../V/IndexLoop.lean) adds the work of sequential calls and takes the maximum of their frame peaks. In the [nested example](../tests/sample_extract.py), `twice` calls `writeFirst` twice. Each call to `writeFirst` calls `writeAt`. Each chain needs three frames. Both chains fit in the same three frames because the first returns before the second starts.

These results cover a compiled call in a specified context. They do not establish equivalence for arbitrary source rewrites. The [extraction tests](../tests/sample_extract.py) compare the order of indexed accesses, grants and final words for the particular rewrites. [Scope tests](../tests/index_call_scope.py) check rejection of unsafe calls and preservation of a reserved slot.

## Check the whole meter loop

The [worked meter example](Interactions.md#extract-a-helper-from-an-amortized-loop) moves a load and a store into `clearAt`. Does that preserve the caller's result for **every** buffer, even with an unpaired word, an out-of-range starting index or a wrapping total?

[`StrideEdit.linked_refines`](../V/StrideEdit.lean) checks the two declarations of `collectCounts` with the actual linker. The original performs the load and store itself. The extracted version links against `clearAt`. Follow the proof in three steps.

1. `path_eq` identifies the visit produced by the compiler in each case. On a miss both paths break. On a hit, `clear_hit` uses the successful check of `pos + 1` to show that the helper finds that same slot. It returns the old word and writes zero. The rest of the visit receives the same array and three words. The edit costs five steps in place and sixteen through the helper.
2. [`Path.Refines.scan`](../V/VisitRefinement.lean) lifts agreement on the state and next decision through all remaining visits, including the last break. It adds work and takes the largest frame peak. [`Tail.Refines.bounded`](../V/VisitRefinement.lean) connects the scan to the caller's return. `link_eq` checks that the linked programs actually use those scans.
3. Inspect `Program.Refines` below. For every buffer, argument vector and free-space allowance, the two bodies agree on completion, returned word, final buffer and scratch use. The original uses no more work or frame space than the extracted version. The theorem also gives the exact grants `11*n + 17` and `17*n + 17` and child depths zero and one. Add one frame for the caller.

This proves preservation for one source transformation. It says nothing about whether a particular pool can afford the larger grant. It also leaves open whether the original implements the intended business rule. A [parser test](../TestSuite/ArrayCalls.lean) compares the declarations in the proof with the example and its in-place variant. The [executable comparison](../tests/stride_edit.py) checks access order, opening credit and a deliberately faulty second collection.

**Reuse the argument.** The [composition rules](../V/VisitRefinement.lean) cover shared continuations, branches and probes. `Path.Refines.traverse` lifts a local comparison through the sequence of scopes. `Scan.Refines.thenPath` composes the result with a changed continuation. The same argument handles counted loops, ordinary repeats and calls. [`Path.Refines.withCall`](../V/IndexCallRefinement.lean) allows a refined helper and continuation together with a cheaper dispatch. The scan comparison can use different pricing methods on the two sides. Each new edit still needs a proof that the states and decisions agree.

## Follow two sink keys

Start with a primary sink numbered 0 and a spare numbered 1. [Rerouting](Pipes.md#redirect-a-partial-write) swaps them and returns `Retry`. Both `[1, 0]` and `[0, 0]` have two handles. Only the first preserves the input keys.

The [identity proof](../V/SinkIdentity.lean) records the keys of the active variant, including repetitions. `Code.KeepsSinks` requires a permutation of those keys on every successful receipt. The property composes through sequencing, pairs, branches and calls when the parts preserve it. `Pipe.duplicate_control` constructs a handwritten Lean body with compatible resource bounds that returns the first key twice. This demonstrates why funding alone cannot justify removing the host check.

`Pipe.Redirect.valid_after` proves the host's two allowed orders for every successful dispatch of the linked `reroute` policy. The proof isolates that declaration and its result type. A [loader test](../TestSuite/SinkIdentity.lean) compares them with the library. The more general claim for every source policy and the behavior of physical I/O are outside this proof.

## Inspect the statements

From the repository root, ask Lean for the statements, the definition of admission and the axioms used by the proofs.

```sh
lake build
lake env lean --stdin <<'LEAN'
import V
#check V.Pool.LinkedExit.linked
#check V.Pool.LinkedExit.settled
#print V.Pool.OwnerBinding.Admitted
#check V.Linear.ReservationSemantics.Source.library_adequate
#check V.Pool.Plan.reservation_binding
#print axioms V.Pool.Plan.reservation_binding
#check V.Pool.LinkedExit.different_exits
#check V.Pool.LinkedExit.different_results
#check V.Pool.Plan.settle_links_cleanup
#print V.Pool.Plan.Cleans
#check V.Pool.LinkedExit.cleanup
#print V.Linear.Elaborated.Refines
#print V.Pool.SampleLog.common
#check V.Pool.SampleLog.transfer
#check V.Pool.SampleLog.refines
#check V.Pool.SampleLog.allowance
#check V.Pool.SampleLog.cleanup
#print V.Borrow.Tail.FixedCall.Receipt
#check V.Borrow.Indexed.Path.call_rejoin
#check V.Borrow.Indexed.Path.call_inline
#print V.Borrow.Tail.Refines
#check V.Borrow.Indexed.Path.call_refines
#print V.Borrow.Indexed.Path.Refines
#check V.Borrow.Indexed.Path.Refines.withCall
#check V.Borrow.Indexed.Path.Refines.scan
#check V.Borrow.Indexed.Path.Refines.nested
#check V.Borrow.Indexed.Path.Refines.amortized_uniform
#check V.Borrow.Tail.Refines.bounded
#print V.Borrow.Program.Refines
#print V.Borrow.Outcome.Refines
#check V.Borrow.StrideEdit.linked_refines
#print V.Linear.Code.KeepsSinks
#check V.Pipe.duplicate_control
#check V.Pipe.Redirect.valid_after
#check V.WordSource.guarantees
#check V.Borrow.Indexed.AddressMachine.resolve
#check V.Relink.Client.receipt
#check V.Relink.Tails.into
#check V.Pool.State.same_call
#check V.Linear.Pattern.route_lookup
#check V.Pool.ownerValue_injective
#check V.Pool.Comparison.sound
#check V.Pool.check_sound
LEAN
lake env lean tests/Audit.lean
```

The [audit](../tests/Audit.lean) checks every declaration in Main and its imported V modules, including private proofs, and follows their dependencies. It allows Lean's `propext`, `Classical.choice` and `Quot.sound` and fails on any other axiom, including a proof placeholder. Inspect an additional result with `#print axioms` followed by its fully qualified name. The theorem statement still needs review. A proof can be valid under assumptions that exclude the case of interest.

## How far does the argument generalize?

| Stage | Evidence and scope | What still needs checking |
| --- | --- | --- |
| Text and imports | [`Names.references_renameOwner` and `calls_renameArray`](../V/LibraryNames.lean) relate renamed declarations to their collected references. | [Parsing](../TestSuite/Parsing.lean), file loading and [visibility](../tests/exports.py) have regression tests. The renaming lemmas assume a name map. |
| Borrowed arrays | [`Borrow.Program` and `Outcome`](../V/Borrow.lean) carry work, storage and frame bounds. A full result preserves the buffer and uses zero scratch. | This rollback guarantee belongs to that operation. An owning function may have made earlier edits. Specific data properties need separate proofs such as [`reverseCapture_correct`](../V/ReverseProof.lean). |
| Early returns | [`Program.guard_word_receipt`](../V/Borrow.lean) counts the actual test and return work on a hit. [`Visit.capped_run`](../V/Visit.lean) relates one prepared visit to a direct call, including argument work. | The visit requires a stable limit and enough capacity. The [timer comparison](Language.md#count-the-evaluations) checks concrete end-to-end receipts. |
| Owning code | [`Linear.Code.run`](../V/Linear.lean) returns a receipt covered by its flow on success. `Ready` separately guarantees a response with sufficient space and an accepting funding gate. | A response can be a refusal. Quantities alone also leave identity open. [Pipe recovery](../V/PipeRecovery.lean) checks both sink keys on return. |
| Public contracts | [`Replacement.portable`](../V/Replacement.lean) uses conformance to the same owning interface and a published progress allowance. [`PortableAt.funded`](../V/LinearAdmission.lean) shows that funding the reference estimate suffices for either body under that allowance. | The conclusion bounds the alternative's receipt. It permits different exits, data and spending. |
| One replacement | [`Plan.checked_binding`](../V/CheckedBinding.lean) handles one checked contract call between unchanged blocks. [`Plan.settle_links`](../V/SourceBinding.lean) uses two owner lookups, a refinement proof and the reference allowance to settle a [valid binding](../V/FundedBinding.lean) on either table. | Prove the lookups and the relationship between the compiled clients for each new source pair. The theorem ends at the binding. |
| Cleanup | [`Plan.settle_links_cleanup`](../V/FundedCleanup.lean) extends that binding through one ordinary drop per returned array. The proof handles nested pairs, counts the steps and restores the remaining live handles. | The output pattern must expose bare arrays. Drops occur in pattern order. Opaque owners, arbitrary continuations and clients that branch on the returned contents require more evidence. |
| Whole pool | [`Pool.check_sound`](../V/Pool.lean) takes a successful check on a Lean pool and register environment. It yields a linked plan, no live handles at exit, a matching trace, bounded peaks and a balanced ledger. | Admission and trace use the same plan. Changing the provider or the input can change the admitted path. [Funding](../V/Funding.lean) summarizes demand for a fixed transfer sequence. |
| Pipe | [`Pipe.Entry.funded`](../V/Pipe.lean) covers a single invocation given bounds on the input footprint and arguments, sufficient space, steps and frames. | [Host I/O tests](../tests/pipe.py) exercise protocol behavior. Scheduler service and physical deadlines remain external. |

## From source costs to optimized code

- **Registers.** [`PricedEntry.guarantee`](../V/Sharing.lean) preserves the source register result under the target summary's fuel and frame premises. The [backend](../V/Lowering.lean) supplies proofs for its primitive effects.
- **Arrays.** [`CertifiedPrice`](../V/ArrayPricing.lean) compares a candidate's bounds with the requested limits. [`Forwarding.linked_refines`](../V/ArrayRefinement.lean) goes further for a specific append wrapper. At equal free space, it preserves completion, buffer and scratch, including refusal, with no greater work or depth. General equivalence of all pricing modes remains open.
- **LLVM experiments.** [`Memory.compiled_receipt`](../experimental/llvm/Memory.lean) checks two V programs that differ by one load. [`Alias.safe_iff`](../experimental/llvm/Alias.lean) shows when a store between two loads can invalidate reuse. Both use the same [checked block](../V/IndexGuard.lean) as the compiler. The proofs concern V. [LLVM and native comparisons](../experimental/llvm/README.md) are separate experiments.
- **RV32.** [`Scan.simulation`](../V/Scan.lean) requires agreement on stopping and preservation of a relation at each live visit. [`Loop.live` and `word_bytes`](../experimental/rv32/RV32/Loop.lean) establish cursor and offset arithmetic in a word model. The [separate replay](../experimental/rv32/README.md) compares compiled behavior. Its [lowering pass](../experimental/rv32/RV32/Lower.lean) rejects calls inside checked blocks. Connecting the emitted instructions and ELF execution to V semantics remains open.

Lean checks the proofs against the definitions. Running the CLI additionally relies on the Lean compiler, runtime and host. The [documentation check](../tests/doc_blocks.py) runs every V fence in the README, guides and examples. It inserts fragments into executable contexts, restores explicitly elided branches from their examples and checks the rejection examples against their expected failures. Use `lake test` for executable regressions and `bash tests/replay.sh` for the [archived AI trials](Evaluation.md). For the intake development trial, replay checks both archived `finishBatch` summaries and expects their tighter grant and peak constants in the new reports. The archived files stay unchanged. Data, receipts and every other field must still match. Keep behavioral controls even when a resource proof passes.
