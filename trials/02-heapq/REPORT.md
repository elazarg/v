# Trial 02 · Bounded selection and merge

**205/205 matching outputs, 0/5 entries meeting the complete specification.** Time and storage ceilings were part of the [task](task/spec.md) before the code was written. All three library operations and both applications missed at least the time requirement. This trial failed.

## Design

A separate Sol session without project history chose a subset of CPython 3.14.4's `heapq`. Only the hash of the task manifest was disclosed before freezing V. The main Codex session was the implementer and evaluator. This single trial measures the submitted translation. It establishes neither a general impossibility result nor human usability.

The [plan](plan.md) allowed 25 minutes. The [baseline](before.json) was locked at 11:36:04 UTC on 2026-12-13. The specification opened at 11:36:09. After trying the public inputs and keeping the [first diagnostics](first-check.txt), the evaluator [sealed](sealed.sha256) the source at 11:37:21, 72 seconds after reveal. The oracle and hidden cases were opened afterwards. CPython regenerated the cases byte for byte. Both the source baseline and the binary digest verified after scoring.

[Selection](attempt/selection.vlib) walks a sorted shortlist once for each new value. Each comparison keeps the better word in the current position and carries the other onwards. Until the shortlist is full the final carry is appended. After that it is discarded. This preserves duplicates. The merge wrapper copies the left input then inserts the right-hand words. The code uses no host selection, sorting, slicing or merging.

Both clients use the shared V library. [Highest readings](attempt/highest_readings.pool) calls `nlargest`. [Cheapest quotes](attempt/cheapest_quotes.pool) calls `nsmallest` twice, copies the first shortlist, merges in the second and takes the prefix. The [fixture binder](attempt/client.py) creates literal input arrays and substitutes the scalar count in fixed pool templates. V cannot package these calls as ordinary nested multi-array functions. The merge API is a two-call wrapper and both clients are pool programs. These are interface limitations even where the observed result matches.

## Measurements

Every case passed preflight, matched the reference and preserved its inputs. The harness also checked refunds and rejected a grant one step short of the first call and a frame limit one below the required depth for each entry. There were no manual proof annotations. The table reports maxima across cases. Reserved and charged steps sum the calls including dispatch. Refunds are immediately reusable, so a sum of reservations is not the required initial grant. Peak cells include the entire pool. All cases reserved two frames.

| Operation | Matched | Max reserved | Max charged | Peak cells | Resource pass |
| --- | ---: | ---: | ---: | ---: | --- |
| nsmallest | 42/42 | 180,355 | 172,227 | 258 | No |
| nlargest | 42/42 | 180,355 | 172,227 | 258 | No |
| merge | 40/40 | 180,380 | 172,249 | 387 | No |
| cheapest_quotes | 39/39 | 912,027 | 869,863 | 966 | No |
| highest_readings | 42/42 | 180,355 | 172,227 | 258 | No |

## Why the bounds fail

Let `n` be the input length and `r = min(k,n)`. At visit `i` a selector scans `min(i,k)` words. Time is proportional to `1 + n + sum(min(i,k))` for `0 ≤ i < n`. Setting `k=n` gives a quadratic number of visits where the task requires `O(1 + n log(1+r))`. At `k=0` the target is constant time and this implementation still visits every input. The inferred batch reservation also assumes one possible append per visit. Even a zero-word result receives capacity `n`. Counting only the initialized result as excluded output space leaves `n-r` spare cells. If the whole destination allocation is excluded, the selectors still fail on time.

With the left input empty, merging `m` right-hand words performs `m*(m-1)/2` inner visits. A two-input merge should take linear time. Copying a nonempty left run can also leave the entire old allocation live during a resize. That temporary allocation can grow with input size, exceeding the constant scratch limit. The cheapest-quotes client inherits both time failures and allocates intermediate shortlists proportional to input lengths even when `k` is small.

Additional scaling probes isolate actual call charges from conservative estimates. Each input is the ascending sequence starting at zero. The merge probe has an empty left run.

| Length | Select zero | Select one | Select all | Merge |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 195 | 510 | 2,715 | 2,723 |
| 32 | 387 | 1,038 | 10,803 | 10,811 |
| 64 | 771 | 2,094 | 43,107 | 43,115 |
| 128 | 1,539 | 4,206 | 172,227 | 172,235 |

At length 128, selecting zero, one or all reserves 180,355 steps including dispatch and allocates 128 slots. The operation must express the effect of `k` on both storage and work. More precise length accounting alone cannot remove the repeated scans.

## What to test next

1. Two independently advancing read cursors and one exact output reservation. Check linear work and a constant number of extra words on empty, skewed and interleaved runs.
2. A caller-supplied word limit that caps output growth and supports a zero-work bypass. Compare the same array with `k` equal to zero, one and its length.
3. Bounded indexed updates with a decreasing loop measure. A heap should be expressible in library code with logarithmic repairs and a live-size invariant.
4. Multi-array composition with temporary owners scoped inside the function. Recheck both clients without pool templates.

These workloads are now development material. Keep the [first measurements](results.json) unchanged on subsequent runs.
