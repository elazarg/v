# Trial 01 · Sorted-array search and insertion

**Partial result on frozen V.** All three library operations and one of two required clients passed. Of 354 hidden cases, 310 ran and matched CPython 3.14.4. The checker rejected all 44 batch cases before execution, including two empty arrays. The two-client requirement failed.

## Method

A separate Sol session selected the [bisect subset](task/spec.md) without the project context or a list of supported features. This was an agent-selected task with an agent evaluator, so the result provides no measure of human usability. [The plan](plan.md) allowed 30 minutes. The specification was opened at 11:12:58 UTC on 2026-12-13 and the [attempt](attempt) was [sealed](sealed.sha256) at 11:13:51 UTC, 53 seconds of wall time later. Hidden cases and the oracle remained unopened until then. The selection, solution and baseline digests were checked. Replaying the [reference](task/reference.py) with the pinned interpreter regenerated [the cases](task/hidden.json) byte for byte. The frozen build passed its full test suite before the attempt and the [baseline](before.json) verified again after scoring.

## Results

Here `n` is the initialized length of the sorted array at entry. Steps are abstract body steps. Each external call costs one more. Frames are checked reservations, including the entry frame. Cell peaks include construction and any overlapping allocations in the whole test pool. The CLI gives no separate dynamic frame counter for these calls.

| Entry point | Correct / required | Step bound | Body steps observed | Frames | Pool peak cells |
| --- | ---: | ---: | ---: | ---: | ---: |
| bisect_left | 82/82 | 32n + 7 | 7–1511 | 1 | 1–97 |
| bisect_right | 82/82 | 32n + 7 | 7–1511 | 1 | 1–97 |
| insort_right | 82/82 | 44n + 7 | 7–2028 | 1 | 2–97 |
| closed_interval_count | 64/64 | 64n + 28 | 28–3036 | 2 | 1–97 |
| insert_batch | 0/44 | rejected | — | — | — |

[Detailed measurements](results.json) include reservations, refunds, total work and diagnostics. Each admitted entry rejected a one-step-short grant and a one-frame-short pool. Searches and interval counts preserved all words. A [separate refusal test](attempt/refusal.v) left a one-word array unchanged and returned 45 of 51 reserved body steps. For a live input of capacity `c`, fixed passes use its existing `1+c` cells. Insertion needs at most `1+c+max(1,2c)` cells including the header and old allocation. These are abstract resource bounds. The comparison with Python tests functional behavior on finite cases.

## What broke

The [interval client](attempt/interval.vlib) reuses both searches. The [batch client](attempt/batch.vlib) needs one insertion call per input element while the destination grows. Its [first diagnostic](first-check.txt) was `a read-only input loop accepts set and conditional or unconditional emit`. Even [empty arrays](attempt/minimal.v) fail because V checks the loop body statically. Explicit `try call` hits the same rule. This is a missing composition rule. It precedes any attempt to solve a cost inequality. [Three literal calls](attempt/repeated.v) produce the public result but cannot consume a runtime array and receive no credit.

A general rule would track both the remaining input and the changing destination length. At visit `i` the destination has at most `n+i` elements. For `m` incoming words the child bounds sum to at most `m*(44n+7) + 22m*(m-1)` before dispatch, argument evaluation and loop costs. The other obligation is storage. If a later insertion fails, the caller must know whether it regains its original array or a committed prefix.

## What a pass can hide

The [translation](attempt/bisect.vlib) uses sequential scans. The task set no logarithmic ceiling. At 47 elements a search spent as many as 1511 steps, and the largest observed refund was 1476. Preserving insertion positions alone does not preserve the binary-search algorithm. Future evaluations should specify intended complexity separately from output equality.

V also lacks a direct unsigned comparison in word expressions. The library repeats a two-limb subtraction in all three loops because element borrows prevent an ordinary array helper call there. The low limb supplies the no-borrow bit, then the high limb determines the order without overflow. Insertion uses a wrapped difference to conditionally exchange two words. All bounds were inferred with no manual proof or host computation of answers. These workarounds make the code harder to audit even where every case passes.
