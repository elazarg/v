# Bounded selection and merge

The [first report](REPORT.md) records **205/205 matching outputs and 0/5 entries meeting the full specification**. The [task](task/spec.md) required time and storage bounds for three library operations and two clients. The [precommitment](plan.md) describes the experiment.

## Replay

Run from the repository root. With Python 3.11 or later, the following checks the recorded result hashes and runs the sealed attempt with the current build. It writes fresh measurements to a separate file. If the compiler has changed, treat those measurements as development results.

```sh
lake build
trial=trials/02-heapq
(cd "$trial" && sha256sum -c first-result.sha256)
python3 -B "$trial/score.py" .lake/build/bin/v > /tmp/heapq-current.json
# Expect reservation differences from the frozen compiler.
diff -u "$trial/results.json" /tmp/heapq-current.json
```

The runner verifies the task and translation digests, checks each program, compares traced output with the reference, and checks input preservation and resource accounting. It also runs scaling probes. The [analysis of the loops](REPORT.md#why-the-bounds-fail) establishes the time violations independently of the measured sample sizes. The checker derives finite budgets for this implementation. The runner does not decide asymptotic complexity.

The [attempt](attempt) includes three intentionally rejected sketches. Their [diagnostics](first-check.txt) show the limits of indexed access, two independent readers and nested calls. The executable cases use [one shared library](attempt/selection.vlib) and fixed pool templates.

For exact replay, the original binary and source archive are kept locally under `.trial-cache/02/` outside version control. The `--verify` option checks the binary digest and requires identical measurements. Regenerating the reference cases requires CPython 3.14.4.

```sh
python3 -B trials/02-heapq/score.py .trial-cache/02/v --verify
python3 trials/02-heapq/task/reference.py | cmp - trials/02-heapq/task/hidden.json
```

## Development replay with two input cursors

The development replay matches **205/205 outputs**. It calls the shared `merge` once for the standalone operation and once on the two shortlists in `cheapest_quotes`. The runner binds fixture inputs and reuses the sealed scorer to check admission, outputs, input preservation, and resource accounting. [Merge library](../../examples/library/combine.vlib)

| Entry | Matched | Max reserved steps | Max charged steps | Peak pool cells | Frames |
| --- | ---: | ---: | ---: | ---: | ---: |
| `merge` | 40/40 | 768 | 768 | 323 | 1 |
| `cheapest_quotes` | 39/39 | 369,167 | 351,687 | 966 | 2 |

`nsmallest`, `nlargest`, and `highest_readings` reproduce their sealed measurements. Standalone merge used up to 172,249 charged steps in the sealed replay. `cheapest_quotes` used up to 869,863. Its selectors still scan the retained shortlist for each value and reserve shortlist capacity based on the input lengths, so the client still misses the required time and storage bounds.

For the standalone call, each emitted value advances one of two cursors by one word. The call charges three steps for setup and dispatch, three per emitted word, and three per comparison. With nonempty inputs of lengths `n` and `m`, it compares the heads at most `n + m - 1` times. It skips comparisons when an input is empty. The checker reserves `n + m` output cells when the destination is empty. The cursors and one call frame use constant scratch space in V's resource model. The table's peak cells include the entire pool, including input construction. A separate six-word probe verifies admission with an exact 57-step grant for pool setup and the call, rejection at 56 steps, and rejection with zero frames.

| Probe length `n` | Empty left | One-word left | Interleaved |
| ---: | ---: | ---: | ---: |
| 8 | 27 | 33 | 96 |
| 16 | 51 | 57 | 192 |
| 32 | 99 | 105 | 384 |
| 64 | 195 | 201 | 768 |
| 128 | 387 | 393 | 1,536 |

The probes report charged call steps including dispatch. The right run has length `n` in each case. The one-word left run precedes all right-hand values, and the interleaved probe uses two runs of length `n`. The recorded data include reserved steps and output capacity for each probe. [Development measurements](development.json)

```sh
python3 -B trials/02-heapq/development.py .lake/build/bin/v > /tmp/heapq-development.json
# The historical grants predate spare-slot pricing.
diff -u trials/02-heapq/development.json /tmp/heapq-development.json
```

## Development replay with scalar guards

The next replay uses the [same cursor merge](../../examples/library/combine.vlib) and adds a leading `if k == 0 { return; }` to each selector and the prefix copy in the [preserved guard-only implementation](guarded.vlib). All 205 reference outputs match. Standalone merge remains the only entry meeting both resource requirements.

The probes below select from 128 ascending words. The step counts include dispatch. Capacity is the number of slots allocated to the fresh destination.

| Requested count | Original charge | New charge | New reservation | New capacity |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1,539 | 3 | 3 | 0 |
| 1 | 4,206 | 4,207 | 180,356 | 128 |
| 128 | 172,227 | 172,228 | 180,356 | 128 |

The zero path spends one step each on dispatch, the guard and the return. The remaining paths pay one more tick for the guard. The checker can select a branch from a parameter before allocation. This version lacks a proof that repeated calls can cap the shortlist at `k`. Even a precise growth proof would leave a quadratic sequence of scans when `k` equals the input length. [Measurements](guards.json)

```sh
python3 -B trials/02-heapq/development.py .lake/build/bin/v --guards > /tmp/heapq-guards.json
diff -u trials/02-heapq/guards-spare.json /tmp/heapq-guards.json
```

## Development replay with bounded growth

The [bounded insertion selectors](../../examples/library/selection.vlib) test the destination length on every visit. The insertion and replacement helpers share a single pass that returns the displaced word. Only the insertion helper appends it. The [same reference suite](bounded.json) still matches 205 of 205 outputs. The selector and client frame budget increased from two to three to account for the shared helper. Standalone merge still uses one frame.

The following figures use 128 ascending inputs and include the pool's one-step invocation charge. The CLI body quote excludes that charge.

| Requested count | Previous capacity | New capacity | Previous grant | New grant | New charge |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 3 | 3 | 3 |
| 1 | 128 | 1 | 180,356 | 4,338 | 3,957 |
| 128 | 128 | 128 | 180,356 | 148,356 | 140,228 |

For positive `k` and a fresh output, at most `r = min(k,n)` words are scanned per visit. The first `r` visits scan lengths zero through `r-1` and the rest scan `r` each. This gives quadratic work at `r = n`. The selectors and their clients still miss the time requirement. Merge remains the only entry meeting both requirements.

The [additional probe](../../tests/selection_baseline.py) varies the cell budget independently of the count. It compares the resulting values with Python, checks that inputs survive, and exercises refusal one cell short. The guarded implementation and its measurements are preserved for comparisons. These are development runs on known cases.

```sh
python3 tests/selection_baseline.py --require-tight
python3 -B trials/02-heapq/development.py .lake/build/bin/v --bounded > /tmp/heapq-bounded.json
diff -u trials/02-heapq/bounded-spare.json /tmp/heapq-bounded.json
```


## Development replay with spare-slot pricing

All 205 outputs still match in both the [guarded](guards-spare.json) and [bounded](bounded-spare.json) replays. Run `bash tests/replay.sh` to compare the current implementation with these reports and the sorted-array replay. Earlier reports keep the prices measured with their original checker.

For the bounded selector on 128 inputs, the zero case still reserves three steps. Requesting one word now reserves 4,211 and spends 3,957. Requesting all words reserves and spends 140,228. These figures include dispatch. A prepared visit can drop the price of copying the prefix, while the scan of that prefix still costs linear work. The four time-bound failures remain.

## Development replay with heaps

The [heap selectors](../../examples/library/heap.vlib) and [two-input merge](../../examples/library/combine.vlib) match [205 of 205 outputs](heap.json). The five entries meet the [time and storage requirements](task/spec.md) under V's abstract word and cell model. The [frozen report](REPORT.md) still records the original five time failures. This is a development replay on known cases.

The following probes include dispatch. The input is ascending. Both inputs to the two-list client have length 128. The middle column of grants isolates the [first heap run](heap-before-pricing.json), before the checker learned to compare shifted logarithmic bounds. Both heap runs charged the same work.

| Probe | Insertion work | Heap work | First heap grant | Revised heap grant | Output slots |
| --- | ---: | ---: | ---: | ---: | ---: |
| 128 words, k = 0 | 3 | 3 | 3 | 3 | 0 |
| 128 words, k = 1 | 3,957 | 4,473 | 13,222 | 7,867 | 1 |
| 128 words, k = 128 | 140,228 | 37,480 | 88,477 | 72,160 | 128 |
| Two lists, k = 128 | 287,768 | 82,272 | 185,412 | 152,778 | 128 |

The one-word case is slower. The full branch still checks the root and calls the sift even if the candidate leaves the root unchanged. The [insertion implementation](../../examples/library/selection.vlib) remains available as a baseline.

### Deriving the bounds

On an empty destination, `nsmallest` builds a max-heap. Its root is the largest retained word. Replacing it with the smaller of the root and the new word, then sifting down, retains the smallest values seen so far. The final pass exchanges the root with the last active element and repairs the shortened prefix. This places the maximum remaining word in its final position. Reversing the comparisons gives `nlargest`. The ordering argument here is informal. The suite checks the result, duplicates, unchanged inputs and resource accounting.

For input length `m` and a positive count, write `r = min(k,m)`. At most `r` slots are reserved before the first edit. The [walk proof](../../V/Descent.lean) bounds either direction by the bit length of the active window. After the [branch comparison](../../V/VisitBound.lean), the inferred direct visit bound is `V(t) = 44*bits(t) + 17`. The final call, including dispatch, costs at most `F(t) = 33*t*bits(t) + 18*t + 4`. The prefix shrinks by one after each extraction.

The [selection theorem](../../V/SelectionBound.lean) bounds both the quote and work of a matching stream by `3 + m*V(r) + F(r)` before outer dispatch. [Tests](../../Workloads/Heap.lean) check that both linked selectors have the required plan and compare the visit and final prices with the formulas. As `r ≤ m`, the cost is `O(1 + m log(1+r))` for positive counts. A zero count costs two body steps and allocates nothing. Each selector needs at most three frames and one fresh allocation of `r` words. These bounds also apply to `highest_readings`.

For `cheapest_quotes`, put `r = min(k,n+m)`. Both selection results have length at most `r`, and their merged intermediate holds at most `2*r` words. The two selectors cost `O(1 + (n+m) log(1+r))` together. Merging and copying the requested prefix add `O(1+r)` steps and intermediate space. At zero, both selectors return immediately, the merge is empty and the copy takes its early exit. Standalone merge still uses a constant number of cursors and one frame and emits each input once.

The checker represents a frozen suffix separately on the Lean host. The model counts that suffix within the original allocation. The proof does not bound host memory or machine time.

```sh
python3 tests/selection_baseline.py --heap
python3 -B trials/02-heapq/development.py .lake/build/bin/v --heap > /tmp/heapq-heaps.json
diff -u trials/02-heapq/heap.json /tmp/heapq-heaps.json
```
