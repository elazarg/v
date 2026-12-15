# Example workloads

Build the CLI once from the repository root.

```sh
lake build
```

Use `play` with a terminal source file. Enter one command per line, followed by a natural number when the command takes an argument. The session ends on `quit`, end of input, or a program's `stop` statement. Redirect an input file to replay a complete session. Each `.in` script has a matching `.out` transcript.

Run `check` to see the static event bounds. Add `--meter` to `play` to see the steps and frames used by each event alongside its configured caps.

## Working with several buffers

```sh
lake exe v trace-index examples/library/gather.v
lake exe v funding examples/library/matrix.v
lake exe v trace examples/library/split-runs.v
```

[Gather](../examples/library/gather.vlib) fetches four offsets. One offset misses the table, so it writes three words. [Matrix multiplication](../examples/library/matrix.vlib) computes `[19, 22, 43, 50]` from two row-major squares. [Split runs](../examples/library/split-runs.vlib) partitions two arrays using successive loans. Check the two final multisets. Their internal order is unspecified.

## Conditional edits and nested visits

```sh
lake exe v trace examples/library/counters.v
lake exe v trace examples/library/selection-sort.v
```

[Bucket counters](../examples/library/counters.vlib) saturate an increment at the largest word, skip a disabled update and ignore a missing bucket. The decay pass returns two live buckets. [Selection sort](../examples/library/selection-sort.vlib) keeps the current position checked while an inner loop searches for a smaller value. It sorts five words in place, including a duplicate and the largest word. Both examples use one frame.

## Calculator

```sh
lake exe v check examples/terminal/calculator.v
lake exe v play examples/terminal/calculator.v < examples/terminal/calculator.in
```

The script adds and multiplies to reach 21, then saves 21 in memory. `take5` calls a checked V function to subtract five with saturation at zero. `compound 2` applies `(total + 2) * 2` four times, taking the total from 16 to 316. `undo` restores 16, and `recall` restores the saved 21. After `reset` and another `take5`, the total is zero and memory still holds 21. [Calculator source](../examples/terminal/calculator.v)

To try an interactive session, omit the redirection and start with `help`. The command `store` changes the saved memory. The one-level `undo` restores the previous total.

## Loyalty stamps

```sh
lake exe v check examples/terminal/tickets.v
lake exe v play examples/terminal/tickets.v --meter < examples/terminal/tickets.in
```

A purchase starts a card with two stamps when the balance is zero or one. Otherwise it adds one stamp. In the checked code, `validatePurchase` either returns zero for new-card issuance or returns the updated balance. Its receipt lets `postPurchase` prove a six-step cost for either outcome, including the nested call. The script tries single purchases, posts a batch, and redeems rewards at five stamps each. A full batch of ten exercises the event limit of 91 steps and three frames through `postBatch`, `postPurchase`, and `validatePurchase`. [Loyalty counter source](../examples/terminal/tickets.v)

## Integer algorithms

```sh
lake exe v check examples/algorithms/algorithms.v
lake exe v play examples/algorithms/algorithms.v < examples/algorithms/algorithms.in
```

| Command | Algorithm and sample result |
| --- | --- |
| `a 1071`, `b 462`, `gcd` | Euclid's remainder algorithm reports 21. Operands can be at most 1,000,000. |
| `fib 12` | Iterative Fibonacci reports 144. Indices range from 0 to 30. |
| `digits 902105` | Repeated remainder and division by 10 report a digit sum of 17. The input can be at most 1,000,000. |
| `square 9801` | Repeated subtraction of successive odd numbers reports root 99. A checked V function advances the odd number. The input can be at most 10,000. |

The script also tries zero, numbers at the input caps, a non-square, and a Fibonacci index above the cap. Fibonacci uses `repeat min(value, 30)` to run exactly the requested number of iterations after validating the input. The other algorithms use fixed loop counts. Euclid and the square test guard each update using the current state. The square test determines the terminal's step cap of 1,915 per event. [Algorithm source](../examples/algorithms/algorithms.v)

## Games

```sh
lake exe v play examples/games/watchfire.v < examples/games/watchfire-win.in
lake exe v play examples/games/blue-lantern.v < examples/games/blue-lantern-win.in
```

- In Watchfire, take one to three embers per turn and try to take the last one before the wind does. The wind's move depends on the embers remaining after your turn. Replay `watchfire-lose.in` with the same source to see the wind win. [Watchfire source](../examples/games/watchfire.v)
- In Blue Lantern, collect samples at the kelp and vent, then return to the hatch with air remaining. The winning script swims to both sites and saves the single jet charge for the return. The losing script uses the jet first and then runs out of air. [Blue Lantern source](../examples/games/blue-lantern.v)

## Queue-to-job pipeline

```sh
lake exe v check examples/pipeline.v
lake exe v trace examples/pipeline.v
```

The pool queues two readings and pops each one directly into a task's register. The first task increments 12 twice and returns 14. The second increments 18 once and returns 19. A canceled trial returns its private fuel and releases the slot before either real task is spawned. Both tasks call a worker whose budget is two steps above its actual cost, so the trace reports a refund each time. The checker reserves up to 36 steps of work and the trace uses 32, leaving four extra steps of liquid fuel. The pool uses one task slot for all three spawns. [Pipeline source](../examples/pipeline.v)

## Explicit limb arithmetic

```sh
lake exe v check examples/limbs.v
lake exe v trace examples/limbs.v
```

The pool parses `123456789012345678901234567890` by multiplying the accumulator by one billion and adding each nine-digit group. It writes the leading group into the low word, then uses `muladd` to propagate carry across the array. The final little-endian words are `[1312754386, 3279151342, 2397638646, 1]`. Reading index zero returns the low word, and the four pops return the words from high to low. The number uses 97 bits and the pool spends 28 steps. [Program](../examples/limbs.v) · [Saved trace](../examples/limbs.out)

Try changing the pool's cell limit to six in a copy of the file. The checker rejects the growth from two to four slots because both allocations and the header are live during the copy. The trace with seven cells shows `cells=5 during=7` for that operation. Popping all four words leaves the four slots allocated until `drop words;`.

These word arrays belong to pools. The integer algorithms above use natural-number terminal state.

## Borrow a limb buffer

```sh
lake exe v check examples/borrow.v
lake exe v trace examples/borrow.v
```

The borrowed `update` function appends a decimal digit to a limb accumulator using the same multiply-add recurrence as the explicit limb example. It reserves room for the carry before visiting any words. The first call has 13 steps in escrow. A live scratch array prevents growth, so the call spends two of those steps and returns 11. The fallback drops the scratch array and has exactly 14 liquid steps for the retry, including the invocation charge.

The retry grows the buffer and adds the digit. A fixed-width increment then clears its carry in the first word and returns on the next visit. It spends seven of its eleven reserved steps. The final little-endian words are `[4294967294, 4294967295, 9]`. The pool spends 43 steps and peaks at seven cells and one frame. [Program](../examples/borrow.v) · [Saved trace](../examples/borrow.out)

Try moving one unit from the first draw to the second in a copy of the program. The retry then needs 14 liquid steps with only 13 available, even though the total host budget is unchanged.

## Practice library for delta coding

```sh
lake exe v check examples/library/codec.vlib
lake exe v trace examples/library/counter.v
lake exe v trace examples/library/accelerometer.v
```

Both clients import the same `codec.vlib` with `use "codec.vlib";` at the start of their pools. Each path resolves relative to its client file. The encoder subtracts the previous sample modulo 2³² and the decoder reconstructs samples with a running sum modulo 2³². The second-order wrappers call the same passes twice with a zero baseline, reusing the array after each call.

| Client | Encoded words | Work and peak frames |
| --- | --- | --- |
| Counter with checkpoint `4294967290` | `[2, 5, 4294967295, 4294967295, 9]` | 104 steps, 1 frame |
| Accelerometer with second-order deltas | `[4294967290, 10, 1, 1, 1]` | 194 steps, 2 frames |

Both traces recover every original word. The counter exercises subtraction underflow and sum overflow. Decoding requires the same baseline and number of passes used to encode. The codec preserves the word count. The checker establishes step and frame bounds, and the transcripts test reversal on these inputs. [Practice library](../examples/library/codec.vlib) · [Counter source](../examples/library/counter.v) · [Counter trace](../examples/library/counter.out) · [Accelerometer source](../examples/library/accelerometer.v) · [Accelerometer trace](../examples/library/accelerometer.out)

## Calibrate an angular encoder

```sh
lake exe v check examples/library/levels.v
lake exe v trace examples/library/levels.v
```

The encoder reports 32-bit phases. In its raw capture format, a zero word marks the end of valid input. `firstPhase` returns the initial sample immediately, or returns the supplied fallback for an empty capture or leading marker. The `calibrate` wrapper stores that scalar with `call firstPhase(buf, origin) into origin;`, then passes it to `subtractPhase` and returns it to the pool. The subtraction stops at the raw marker and preserves the remaining words.

The first capture wraps from `4294967295` to `2`. Its origin is `4294967293`, and offsets measured from that origin are `0`, `2`, and `5` modulo 2³². The marker and trailing `77` stay in place. In the calibrated data a zero offset represents the origin, so consumers use the valid length from the raw capture format. Both the leading-marker and empty captures return the fallback origin `8`. [Calibration library](../examples/library/levels.vlib) · [Example pool](../examples/library/levels.v)

The [trace](../examples/library/levels.out) spends 92 steps. The final call on the empty capture needs 14 free steps including the invocation, even though it spends only 12. Reducing the initial 93-step grant by one stops admission there. The reference suite checks 261 captures with four fallback values each. It splits each raw sequence at the marker before calculating offsets and checks both the result and the exact work.

## Append and verify a packet check word

```sh
lake exe v trace examples/library/packet.v
```

The [packet](../examples/library/packet.v) starts with `[4294967295, 3]`. Their sum modulo 2³² is 2. The function returns the additive inverse, `4294967294`. The pool pushes that value into the same buffer after the function returns. The push costs four steps and briefly uses seven cells as the buffer grows.

A second call checks the complete packet and pushes zero to a queue. Changing the second word to 4 raises the sum by one, so the next check returns `4294967295`. The [trace](../examples/library/packet.out) pops those results in order and accounts for all 80 steps. Peak storage is eight cells with both results queued. Independent tests add the seed, the original words and the check word as unbounded natural numbers, then verify that the total is divisible by 2³² across 264 cases.

## Append to a journal and return a checksum

```sh
lake exe v check examples/library/journal.vlib
lake exe v trace examples/library/journal.v
lake exe v trace examples/library/journal-retry.v
```

The [journal library](../examples/library/journal.vlib) appends a word and returns the additive check word for the updated segment. `appendRecord` supplies a zero seed and forwards either exit. [The first client](../examples/library/journal.v) appends zero and five. Its [trace](../examples/library/journal.out) shows two queue entries, zero and 4294967291. The client spends all 56 steps and peaks at six cells and three frames.

[The retry client](../examples/library/journal-retry.v) starts with a full one-word log and a scratch allocation. It needs space for a new two-word block. The [first attempt](../examples/library/journal-retry.out) reserves 24 body steps and spends six, returning 18. No result enters the queue. Dropping the scratch allocation leaves 28 free steps, exactly enough for the retry with its invocation charge and a three-step queue push. The successful checksum is zero. The entire client spends 62 steps and peaks at five cells and three frames.

The helper `checksum` deliberately publishes `5*n*n + 5` for a linear implementation costing `5*n + 5`. This exercises the [shifted polynomial proof](Design.md#searching-for-a-bound-proof) and shows how an overly generous interface affects its callers. At length two, the caller reserves 25 steps, spends 15 and recovers ten. Changing the declaration to `steps infer` yields a tighter interface.

Reference checks cover 17 entry lengths, four appended words, three seeds and the zero-seed wrapper. The 272 successful cases include spare capacity and growth. The 96 refusal cases give the full buffer one cell less than required. The suite checks the entire log, checksum, capacity, temporary cells, work, refund and frame peak.

## Continuation, concatenation and framing

```sh
lake exe v trace examples/library/continued.v
lake exe v trace examples/library/concatenate.v
lake exe v trace examples/library/framing.v
```

| Client | Steps drawn | Steps spent | Peak cells | Frames |
| --- | ---: | ---: | ---: | ---: |
| [Verify after append](../examples/library/continued.out) | 69 | 69 | 5 | 4 |
| [Concatenate and checksum](../examples/library/concatenate.out) | 265 | 265 | 35 | 1 |
| [Frame and retry](../examples/library/framing.out) | 258 | 240 | 35 | 1 |

The [journal wrapper](../examples/library/continued.vlib) reserves 42 body steps. The blocked attempt spends 11 and refunds 31, skipping the scan. After releasing scratch the successful attempt spends all 42. The scan includes the new word and returns a successful zero. Only this result reaches the queue.

[Concatenation](../examples/library/concatenate.vlib) appends two blocks twice, reversing their order and changing the seed. The receipts are 103 and 104. The second call reserves 122 body steps and spends 114. Its five destination words and capacity eight contribute two units of initial potential. The two input lengths contribute 105 steps. Including setup and dispatch the whole client now needs 265 steps, down from 363.

[Framing](../examples/library/framing.vlib) converts `[23, 0, 42, 0, 13]` to `[23, 0, 0, 42, 0, 0, 13, 0, 1]`. A staging allocation blocks growth. The dry pass and refusal spend 53 of 153 reserved body steps, leaving the destination empty. Releasing staging makes room for the largest resize with eight old and sixteen new cells live together. The retry spends 125 body steps. Empty input still produces the two-word marker.

Reference tests cover 576 concatenations and 32 frames, including prefilled destinations, spare capacity, long runs of zeros and maximal words. They calculate the expected content, work and peak independently. Whenever growth needs extra space they also test refusal just below the required capacity. CLI tests lower each client's draw by one and require preflight rejection.

## Retry an owned reservation and price a zero call

```sh
lake exe v trace examples/library/tickets-retry.v
lake exe v trace examples/library/padding.v
```

The retry client attempts a run and writes a one-word marker if the run is refused and the marker fits. Its proof clauses check caps for widths zero and one. The sweep covers 3,711 executions across 77 capacity and width pairs. The general price is tight for 48 grants and 70 peaks. Specializing the two widths brings those counts to 62 grants and 77 peaks, which also match pricing with concrete word arguments. [Retry experiment](Ownership.md#retry-experiment) · [Retry trace](../examples/library/tickets-retry.out)

The padding function's `prove { when count == 0 infer; }` publishes a two-frame price for zero. The general price allows three frames because the refusal arm can call a marker helper. The two-frame pool spends 12 steps including setup and cleanup. Removing the proof clause still lets pool preflight price the concrete zero call at two frames. [Padding source](../examples/library/padding.v) · [Padding trace](../examples/library/padding.out)

## Apply gain stages to a block of samples

[Gain stages](../examples/library/gains.v) uses the same batch rule as [sorted insertion](../trials/01-bisect/attempt/batch.vlib) with a fixed-length helper. Each visit applies a percentage to the whole sample block. Applying 50% and then 200% turns five into four because the intermediate value truncates to two. The [trace](../examples/library/gains.out) shows a 44-step body with no resize. The body now reserves exactly 44 steps. The entire client runs with 61 steps including setup, dispatch, reads and drops.

## Search sorted words

The client counts keys in a closed interval, checks multiplicity, then inserts one word and a batch. The first two searches distinguish the boundaries of a run of identical values and spend 18 and 14 body steps. The last batch reuses capacity eight. It reserves and spends 338 body steps because each insertion enters with a spare slot. The client draws and spends 655 steps and peaks at 16 cells and three frames. [Search client](../examples/library/search.v) · [Search trace](../examples/library/search.out)

## Merge sorted runs and schedule events

The [two-cursor client](../examples/library/combine.v) first merges sorted numbers, then schedules sensor and timer events by priority. Both heads start with priority one. The predicate chooses the left event on ties, so the encoded output starts with 121 then 131. The [trace](../examples/library/combine.out) shows checksum 146, a total of 176 steps, 19 peak cells and one frame.

## Composing pool calls

```sh
.lake/build/bin/v trace examples/library/parcel.v
.lake/build/bin/v trace examples/library/tally.v
.lake/build/bin/v quote examples/library/tally.v tally direct 1 4 999 999
```

The [parcel client](../examples/library/parcel.v) selects three light and three heavy parcels from seven. The widths are 26, 17 and 8. With tolerance 10, two pairs exceed the limit by a total of 23. Its [trace](../examples/library/parcel.out) records status zero, 1,120 steps, 21 peak cells and three frames. The [two-provider replay](../trials/03-parcel-audit/DEVELOPMENT.md) includes refusals on each selector.

The [score tally](../examples/library/tally.v) reads a threshold of four from the rules, counts four qualifying plays and sums 25 points. The [trace](../examples/library/tally.out) shows the unchanged match identifier 9001 and the count delivered to a queue. The final quote gives the report only one initialized field and four slots. It reserves two body steps to refuse before scanning either log.

## Select a shortlist

The selection client requests zero and then two high readings from the same array. The zero guard spends two body steps and leaves the destination empty. Each two-word selector reserves 152 body steps, spends 148 and leaves capacity exactly two. The high selector keeps both copies of eight, and the low selector keeps `[2, 4]`. The client checks the first word of the high shortlist separately. It draws 375 steps, spends 373 and peaks at 10 cells and three frames. [Selection client](../examples/library/selection.v) · [Selection trace](../examples/library/selection.out)

Both selectors shift a word through the ordered shortlist on every visit. Below the cap, the insertion helper appends the displaced word. At the cap, the replacement helper discards it. With a fresh destination, scanning `m` input words for a positive limit `k` takes at most `O(m * (1 + min(m, k)))` work. The work can still grow quadratically when the limit rises with the input length. [Selection library](../examples/library/selection.vlib)

## Retry through a common selector contract

[Shortlist](../examples/library/shortlist.v) runs under a [single interface](../examples/library/shortlist.vlib). After refusal the [trace](../examples/library/shortlist.out) shows 1,693 free steps. Dropping the temporary array leaves 1,692, exactly the public body grant plus one invocation step. [The substitution suite](../tests/shortlist.py) repeats it with insertion and checks that both providers reject spending one step of unpromised savings.

## Mix live and imported leaderboard scores

[Scores](../examples/library/scores.v) first submits 70, imports 30, 90 and 40, then submits 80. The same helper handles standalone calls and each remote score. A padded direct price of `20*n + 24` gives a batch grant of 208. Inline pricing gives 154. The [direct trace](../examples/library/scores.out) peaks at ten cells during the copy and finishes with `[90, 80, 70]`.

## Aggregate overflow in a bounded telemetry log

The telemetry client starts with `[10]` and reads `[20, 30, 40]` with a limit of two and overflow weight two. The first attempt needs two free cells to allocate the new buffer and has one available. Refusal spends three of 46 reserved body steps and preserves `[10]`. Dropping the scratch array makes room for the retry, which spends 38 of its 46 reserved body steps, copies the original word once, appends 20 and folds the weighted values of 30 and 40 into the first word, yielding `[150, 20]`. The saturated call starts at capacity with zero free cells. It reserves and spends 45 body steps, processes all three readings and leaves `[330, 20]` in the same two slots. The client draws and spends 110 steps and peaks at nine cells and two frames. [Telemetry client](../examples/library/telemetry.v) · [Telemetry trace](../examples/library/telemetry.out)

## Reverse a capture and encode pair deltas

The indexed client reverses an oldest-first capture using `swap capture[pair] capture[len(capture) - 1 - pair];` under `for pair in 0 .. len(capture) / 2`. The encoder then loads the two samples at `2 * pair` and `2 * pair + 1`, subtracts the first from the second using wrapping word arithmetic, and stores the delta in the second slot. The decoder adds the first sample back. Reversal leaves an odd-length capture's middle word in place and both delta passes leave the final unpaired word intact. [Indexed library](../examples/library/indexed.vlib) · [Indexed address proof and work model](Resources.md#walking-an-array-by-index)

On five words, the combined reverse and encode reserves 102 body steps and spends 82. The decode reserves 67 and spends 53, recovering `[9, 0, 4, 4294967295, 8]`. The client draws 169 steps, spends 157, and peaks at 13 cells and two frames. The indexed passes keep the original capacity. The workload compares direct and inlined execution with reference results for lengths zero through 32 and word edge cases. It also checks exact charges, the default divisor, and rejection of underflow, out-of-bounds addresses, invalid names and invalid factors or divisors. [Indexed trace](../examples/library/indexed.out) · [Indexed workload](../Workloads/Indexed.lean)

## Repair a heap and search a tree

The [descent client](../examples/library/descent.v) repairs a max-heap whose two subtrees are already heaps. At each level it selects the larger available child and stops if the parent is already large enough. The original root moves through indices 0, 2, 5 and 12. The [trace](../examples/library/descent.out) shows 114 of 140 body steps spent. The same [library](../examples/library/descent.vlib) searches a different complete tree in breadth-first order, finding 11 in 68 steps and ruling out 16 in 76. The pool uses 349 steps, 25 cells at peak and one frame.

The [workload](../Workloads/Descent.lean) enumerates sequences of up to seven words over zero, one and the largest word. For every input meeting the subtree precondition it checks the heap relation and preservation of the multiset. It also exercises larger lengths around powers of two. Membership tests construct ordered trees by labeling nodes in order, try both present and absent keys, and check that the array is unchanged. Both call modes run the same cases.

## Select with a heap

The [heap client](../examples/library/heap.v) asks for zero readings, then keeps the highest four of eight, copies a two-word prefix and separately takes the lowest four. The results are `[12, 8, 8, 8]`, `[12, 8]` and `[1, 2, 3, 4]`. A final upward walk sums the labels at 7, 3, 1 and 0, returning 22. The pool needs a grant of 2,060 steps, spends 1,266 and peaks at 18 cells and three frames. [Trace](../examples/library/heap.out)

The [library](../examples/library/heap.vlib) borrows the same sift-down routine as the earlier tree example. After each append, a new leaf can travel toward the root. A replacement at capacity needs no extra allocation. At the end, each extracted word leaves the active window before the next sift. [Ascent tests](../Workloads/Ascent.lean) and [composition tests](../Workloads/Heap.lean) cover both call modes. Run `python3 tests/selection_baseline.py --heap` to compare both selectors with Python under exact and generous budgets.

## Quote batches with a spare slot

The spare-slot workload checks single-array pool quotes at full and spare capacity, including growth refusal and exact refunds. For a batch of three input words with sufficient capacity, an inferred append helper yields a 17-step direct body quote and a 14-step inline quote. Starting with a full two-word destination and space for preallocation adds two copy steps. A short allocation refuses before any helper runs. With an explicit helper contract of `10*n + 20`, the same spare-capacity batch quotes 161 body steps on the direct target and 14 on the inline target. [Spare-slot workload](../Workloads/Spare.lean) · [Pricing rules](Resources.md#pricing-an-existing-spare-slot)

## Holding owners between calls

```sh
.lake/build/bin/v trace examples/library/duplex.v
.lake/build/bin/v trace examples/library/spool.v
.lake/build/bin/v trace examples/library/lights.v
.lake/build/bin/v trace examples/library/labels.v
.lake/build/bin/v trace examples/library/stereo-codec.v
.lake/build/bin/v trace examples/library/relay.v
.lake/build/bin/v trace examples/library/log-policy.v
.lake/build/bin/v trace examples/library/contract-log.v
.lake/build/bin/v trace examples/library/ranked.v
.lake/build/bin/v trace examples/library/forecast.v
.lake/build/bin/v trace examples/library/parcel-report.v
.lake/build/bin/v trace examples/library/heartbeat.v
.lake/build/bin/v trace examples/library/audit.v
.lake/build/bin/v trace examples/library/parcel-audit.v
.lake/build/bin/v trace examples/library/recheck.v
.lake/build/bin/v trace examples/library/window.v
.lake/build/bin/v trace examples/library/preview.v
```

| Client | What to look for | Steps spent | Peak cells | Frames |
| --- | --- | ---: | ---: | ---: |
| [Resumable calibration](../examples/library/resumable-calibration.v) | Keep a cursor in the first initialized word. Pause one batch, finish a second early and resume the first. The [library](../examples/library/resumable-calibration.vlib) proves a 51-step grant per advance. [Trace](../examples/library/resumable-calibration.out) | 233 | 12 | 2 |
| [Checksum repair](../examples/library/checksum-repair.v) | Use a [returned residual](../examples/library/checksum-repair.vlib) to correct the first field, then repeat and skip the write. [Trace](../examples/library/checksum-repair.out) | 66 | 7 | 2 |
| [Signal review](../examples/library/signal-review.v) | Hold two [opaque reviews](../examples/library/signal-review.vlib) until the background arrives. Correct one block, retain a saturated block and cancel a later review. [Trace](../examples/library/signal-review.out) | 115 | 7 | 2 |
| [Booking](../examples/library/booking.v) | Carry a ticket width through two contract calls behind the [exported adapter](../examples/library/prepare.vlib). Retry in place and handle a subsequent refusal. [Trace](../examples/library/booking.out) | 34 | 4 | 3 |
| [Prepared log](../examples/library/allowance.v) | Move a capacity guarantee through a private pair and reorder its fields on return. [Trace](../examples/library/allowance.out) | 34 | 8 | 2 |
| [Funded settlement](../examples/library/settlement.v) | Settle two 33-word reservations with nine new credits, drawing cleanup for the caller afterward. [Trace](../examples/library/settlement.out) | 91 | 68 | 2 |
| [A first](../examples/library/settlement-a.v) | Abort the only successful reservation. Retry A using its retained spare capacity. [Trace](../examples/library/settlement-a.out) | 38 | 7 | 2 |
| [B first](../examples/library/settlement-b.v) | Change only the order of acquisition. A now lacks space to grow even though both orders occupy six cells after abort. [Trace](../examples/library/settlement-b.out) | 33 | 7 | 2 |
| [Stereo recording](../examples/library/duplex.v) | Cancel the first reservation when the second fails. Retry, commit, then cancel a preview. A grant of 72 is needed before the last refund. | 71 | 9 | 2 |
| [Print spool](../examples/library/spool.v) | Keep three requests in one object. Release, retract and finish them separately. | 51 | 9 | 3 |
| [Two light strips](../examples/library/lights.v) | The shorter strip finishes. The longer returns with its third lamp untouched. | 102 | 9 | 2 |
| [Label editor](../examples/library/labels.v) | Stop after two characters, changing `a-b` to `A-b`. | 58 | 7 | 1 |
| [Stereo codec](../examples/library/stereo-codec.v) | [Encode and decode](../examples/library/stereo-codec.vlib) unequal channels with a wrapping delta and a named starting sample. [Trace](../examples/library/stereo-codec.out) | 126 | 9 | 2 |
| [Telemetry relay](../examples/library/relay.v) | [Return both buffers](../examples/library/relay.vlib) on refusal. Release a packet, then retry to produce `[40, 10, 1, 5]`. [Trace](../examples/library/relay.out) | 65 | 12 | 3 |
| [Compact recording](../examples/library/log-policy.v) | [Retry internally](../examples/library/log-policy.vlib) with a limit of two. Fold overflow into the first word to obtain `[80, 20]`. Two of the 70 credits remain. [Trace](../examples/library/log-policy.out) | 68 | 9 | 3 |
| [Recording through a contract](../examples/library/contract-log.v) | [Call a second ownership function](../examples/library/contract-log.vlib) that borrows a stream by its public name. Preflight requires 107 steps and [settlement](../examples/library/contract-log.out) returns 37. | 70 | 9 | 4 |
| [Job ranking](../examples/library/ranked.v) | [Retry with a smaller shortlist](../examples/library/ranked.vlib) after a four-slot request fails. The heap provider returns `[2, 4]` with a 1,719-step pool budget. [Trace](../examples/library/ranked.out) | 206 | 8 | 5 |
| [Forecast](../examples/library/forecast.v) | [Extend the input](../examples/library/forecast.vlib) by two jobs estimated at six units each. Report the three longest as `[8, 6, 6]`. The pool budget is 1,716 steps. [Trace](../examples/library/forecast.out) | 240 | 9 | 4 |
| [Parcel report](../examples/library/parcel-report.v) | [Commit the first two fields](../examples/library/parcel-report.vlib) while keeping batch number 202. [Trace](../examples/library/parcel-report.out) | 1,123 | 23 | 3 |
| [Heartbeat monitor](../examples/library/heartbeat.v) | [Merge timestamps](../examples/library/heartbeat.vlib) and find the longest gap since time 10. The gap lasts 15 ticks from time 40. [Trace](../examples/library/heartbeat.out) | 343 | 23 | 2 |
| [Owned parcel audit](../examples/library/audit.v) | [Run both selectors and the report](../examples/library/audit.vlib) inside one call. Reuse the same weights and recover both shortlists. [Trace](../examples/library/audit.out) | 1,118 | 21 | 4 |
| [Two-owner parcel audit](../examples/library/parcel-audit.v) | [Compute the pair count and scope both shortlists](../examples/library/parcel-audit.vlib). The [call](../examples/library/parcel-audit.out) goes from 12 live cells to 20 and back to 12. | 1,125 | 20 | 5 |
| [Two tolerances](../examples/library/recheck.v) | [Reuse scratch](../examples/library/recheck.vlib) through a public zero-growth promise. The [trace](../examples/library/recheck.out) shows 15 cells before and after the calls, eight more at peak, and reports `[2, 23]` and `[1, 6]`. | 2,236 | 23 | 7 |
| [Alert windows](../examples/library/window.v) | [Count then acknowledge](../examples/library/window.vlib) alerts in the first two records, then handle the last three. The middle alert remains open in the [trace](../examples/library/window.out). | 95 | 13 | 2 |
| [Job preview](../examples/library/preview.v) | [Select the shortest jobs](../examples/library/preview.vlib) and accumulate their durations. Append 2 and 7 after queue identifier 901. [Trace](../examples/library/preview.out) | 269 | 13 | 4 |

## Features by example

| Feature | Example |
| --- | --- |
| Nested calls and loops with exact symbolic step costs | [Nested](../examples/nested.v) |
| An upper-bound contract and a rejected under-budget contract | [Contracts](../examples/contracts.v), [Over budget](../examples/over-budget.v) |
| A branch that changes cost based on the entry register | [Conditional](../examples/conditional.v) |
| Receipt by returned register and exact pricing recovered by a caller | [Receipt](../examples/receipt.v), [Loyalty stamps](../examples/terminal/tickets.v) |
| Frame bounds and target pricing with inlining | [Frames](../examples/frames.v), [Receipt](../examples/receipt.v), [Loyalty stamps](../examples/terminal/tickets.v) |
| Products, focused blocks and side matches | [Stereo](../examples/library/duplex.v), [Print spool](../examples/library/spool.v) |
| Local word bounds, zero tests and scratch scopes | [Parcel audit](../examples/library/parcel-audit.vlib), [Job preview](../examples/library/preview.vlib) |
| Direct prefix commit and partial scratch acquisition | [Parcel audit](../examples/library/parcel-audit.vlib), [Exact-space cases](../tests/parcel_audit.py) |
| Reordering owners and committing a two-reader report | [Owned parcel audit](../examples/library/audit.v), [All four exits](../tests/audit.py), [Heartbeat monitor](../examples/library/heartbeat.v) |
| Quadratic contracts and repricing after growth | [Job ranking](../examples/library/ranked.v), [Forecast](../examples/library/forecast.v), [Both providers](../tests/ranked.py) |
| Substituting stream providers inside ownership calls | [Recording through a contract](../examples/library/contract-log.v), [Provider swap](../tests/nested.py) |
| Borrowing from owned functions and reusing refunds | [Stereo codec](../examples/library/stereo-codec.v), [Relay](../examples/library/relay.v), [Compact recording](../examples/library/log-policy.v) |
| Use one named calculation in an array scan, an owning edit and a pool | [Temperature calibration](../examples/library/temperature-offset.v), [Price and scope tests](../tests/word_functions.py) |
| Pass expressions to both kinds of call and check a wrapping sum | [Page checksum](../examples/library/checksum.v) |
| Pad a frame through a published append contract | [Computed width](../examples/library/operands.v) |
| Sort up to three words with nested checked positions | [Sorting network](../examples/library/network.v), [Short inputs and inversions](../tests/checked_index.py) |
| Keep a checked position across a helper call and read the updated value | [Shipping full boxes](../examples/library/shipping.v), [Worked budget](Interactions.md#count-a-call-that-runs-and-one-that-is-skipped), [Scopes and readers](../tests/index_call_scope.py) |
| Compute a drop with a shared store after two checks | [Sample drops](../examples/library/sample-drops.v), [Expanded and factored paths](../tests/join.py) |
| Compress parent links only after finding a root | [Two bounded passes](../examples/library/links.v), [Cycle and missing-link tests](../tests/bounded.py) |
| Clear alternating counts with a fixed helper and a stride proof | [Meter counts](../examples/library/stride-edit.v), [Repeat the collection](../tests/stride_edit.py), [Idle and advancing calls](../tests/amortized_calls.py) |
| Extract the store in both algorithms and compare the work and access order | [Cost comparison](Interactions.md#can-a-helper-perform-the-store), [Extraction tests](../tests/sample_extract.py) |
| Compare adjacent words in a bitonic prefix | [Peak search](../examples/library/peak.v) |
| Bracket a sorted key exponentially and refine it by bisection | [Galloping search](../examples/library/gallop.v), [Two visit limits](../tests/gallop.py) |
| Log packet gaps across a sequence wrap and handle a full pool | [Packet gaps](../examples/library/packet-gaps.v) |
| Replace the oldest reading with no free space | [Rolling window](../examples/library/rolling.v) |
| Reject a suffix and replace it in a full pool | [Rollback](../examples/library/rollback.v) |
| Read the last sample on one channel and repair only the trailing gap on another | [Backfill](../examples/library/backfill.v) |
| Forward and reverse visit limits, snapshot and early return | [Alert windows](../examples/library/window.vlib), [Boundaries and forwarding](../tests/limited.py) |
| Net debit and retained growth across contract calls | [Two audits](../examples/library/recheck.vlib), [Refusal and recovery](../tests/residuals.py) |
| Portable retry and delivery proofs with public exit conditions | [Contract calls](../examples/library/portable-retry.v) |
| Parameter-dependent guarantees through opaque tickets and owner reordering | [Capture missing samples](../examples/library/variable-retry.v) |
| Spare capacity on a particular exit, permutation and retry in a full pool | [Reservation settlement](../examples/library/spare-retry.v) |
| Private word cells, early close and reuse at full capacity | [Library walk and built-in comparison](../examples/library/word-walk.v), [Segmented delta](../examples/library/segmented-delta.v) |
| Yielding, resuming and cancelling a buffer walk | [Light strips](../examples/library/lights.v), [Label editor](../examples/library/labels.v) |
| Opaque owners, public exits, grants, cancellation and refusal | [Outstanding tickets](../examples/tickets.v), [Retry with a smaller request](../examples/library/tickets-retry.v), [Routed tickets](../examples/library/ticket-routing.v) |
| Checked ownership caps and conditional prices | [Retry caps](../examples/library/tickets-retry.v), [Zero-count padding](../examples/library/padding.v) |
| Queue ownership, reversal potential, and cell accounting | [Pool](../examples/pool.v) |
| Passing a live word, branching on success and committing a report | [Parcel audit](../examples/library/parcel.v), [Score tally](../examples/library/tally.v) |
| Explicit word arithmetic, initialized indices, and overlapping resize capacity | [Limbs](../examples/limbs.v) |
| Mutable array borrow, resize fallback, early return, and escrow refunds | [Borrow](../examples/borrow.v) |
| Shared libraries, wrapping word arithmetic, and nested borrowed calls | [Delta codec](../examples/library/codec.vlib), [Counter](../examples/library/counter.v), [Accelerometer](../examples/library/accelerometer.v) |
| Returning a scalar from an array function and passing it to another borrow | [Encoder calibration](../examples/library/levels.v) |
| Pushing a returned word to the original array or a queue | [Packet](../examples/library/packet.v) |
| Fallible word results, forwarding, delivery and recovery | [Journal](../examples/library/journal.v), [Retry](../examples/library/journal-retry.v) |
| Bind a possibly growing child and scan its result | [Journal verification](../examples/library/continued.v) |
| Fallible array loans, refusal and retry through an owning contract | [Sample ingestion](../examples/library/ingest.v) |
| Replacing a provider in a nested caller under shared space pressure | [Audited reports](../trials/08-reports/REPORT.md) and [typed proof](../Workloads/Report.lean) |
| Shared input loans, private words and record fields | [Concatenation](../examples/library/concatenate.v) |
| Conditional output, repeated resizing and a final marker | [Framing](../examples/library/framing.v) |
| Binary partition search, unsigned comparisons, selection and bit-length budgets | [Sorted-array queries](../examples/library/search.vlib) |
| Upward traversal, post-append calls, shrinking prefixes and final passes | [Heap selectors and path sum](../examples/library/heap.vlib) |
| Data-dependent descent and scoped successors | [Heap repair and lookup](../examples/library/descent.vlib) |
| Single checked position, selected-arm refund and saved cursor | [Channel quota](../examples/library/channel-quota.v), [Resumable calibration](../examples/library/resumable-calibration.v) |
| Indexed loads, stores and swaps with checked natural addresses | [Capture reversal and pair deltas](../examples/library/indexed.vlib) |
| Two input cursors, priority comparison and emission | [Merge and event scheduling](../examples/library/combine.vlib) |
| Pricing a stream guard from scalar arguments | [Shortlist selection](../examples/library/selection.vlib) |
| Capped allocation with in-place updates after saturation | [Shortlist selection](../examples/library/selection.v) · [Telemetry overflow](../examples/library/telemetry.v) |
| Calling a helper once per input word | [Gain stages](../examples/library/gains.v), [Batch insertion](../trials/01-bisect/attempt/batch.v) |
| Private job fuel, a task slot, and a refund larger than the guaranteed amount | [Tasks](../examples/tasks.v) |
| Feeding queued values into jobs, cancellation, and slot reuse | [Pipeline](../examples/pipeline.v) |
| Persistent terminal state, parameterized commands, and calls to checked functions | [Calculator](../examples/terminal/calculator.v), [Algorithms](../examples/algorithms/algorithms.v) |
| Fixed and input-dependent bounded loops, remainder, and division | [Algorithms](../examples/algorithms/algorithms.v) |
| Checked calls with input-dependent bounded sizes | [Watchfire](../examples/games/watchfire.v), [Blue Lantern](../examples/games/blue-lantern.v) |
| Win and loss outcomes that stop a session | [Watchfire](../examples/games/watchfire.v), [Blue Lantern](../examples/games/blue-lantern.v) |

The scripted terminal sessions cover representative successful commands, several domain limits, and win and loss outcomes. They leave input protocol edge cases such as malformed lines, missing arguments, and EOF to separate CLI checks. The pool examples show successful ownership transfers. Tests cover rejected transfers and uses of stale handles.

## Adding an example

`lake test` discovers every `.v` and `.vlib` file under `examples/`. It checks that the working examples collectively contain each constructor of the source grammar, plus explicit frame and receipt clauses. [Workloads.lean](../Workloads.lean) derives that checklist from the syntax types. It also runs each accepted register function at zero and positive inputs under source, direct and inline semantics. The deliberately rejected `over-budget.v` has a separate diagnostic check.

- For a terminal, add a sibling `name.in` or several `name-scenario.in` files. Exercise every handler across those scripts. Finish each with `quit` or a move that reaches `stop;`. Save the expected standard output of each session in the matching `.out` file without the meter.
- For a library, add pool clients that reach its functions. The suite checks the library independently and follows calls from traced pool operations to helpers. Use reference tests to check behavior on inputs beyond the transcripts.
- For a pool, save the expected `trace` output in the sibling `name.out` file.
- Review the expected results against the problem being solved. The suite compares complete transcripts and checks terminal commands separately. A syntax occurrence alone cannot establish that every branch works. Add boundary tests or a reference calculation where practical.

The algorithm checks compare every accepted square input with Lean's integer square root, every Fibonacci index with a reference recurrence, and selected digit sums and GCD pairs with independent calculations. To compare function lowerings on a real terminal, use the following commands.

```sh
lake exe v price examples/terminal/tickets.v postBatch direct
lake exe v price examples/terminal/tickets.v postBatch inline
lake exe v price examples/terminal/tickets.v postBatch auto '6*n + 1' 0
```

The batch costs `8*n + 1` steps with two call frames under direct lowering and `6*n + 1` with zero frames after inlining. The terminal itself still calls the source version.
