# Parcel audit after adding computed pool arguments

The [new client](../../examples/library/parcel.v) passed **18 of 18 cases with each selector library**. The [original attempt](REPORT.md) remains at 13 of 14. The replay uses known inputs and a revised client, so it measures progress on an observed problem. It gives no new estimate of success on unseen libraries.

## What changed

For five weights and a maximum word request, the old client asked for five slots. The first selector refused with four free. The new client computes `min(k, len(weights) / 2)` in V and asks each selector for two. The report becomes `[2, 55]`. The [smaller example](attempt/failing_fixture.json) with two weights and two slots now returns `[1, 1]` and status zero.

The client tests for zero before creating temporary handles. Zero pairs clear the existing two fields without creating either shortlist. Otherwise the client saves the count and passes it by value twice. Success of the first call enables the second. Either refusal sets status to one, preserves both report words and skips the scan. Common cleanup drops the temporary handles. No allocation is used to simulate a branch.

On success the scan alternates low and high ranks, saturates the sum on overflow and commits both fields together. Each reader has length `p` when the providers satisfy their functional specification. The scan's inferred grant for positive `p` is `20 + 42*(2*p) + 3*(2*p-1) = 90*p + 17`. The two selections each reserve the common body grant `77*n*n + 113*n + 7`. Dispatch and the named argument cost two more steps per selector. Outside fixture setup, the rest of the client does constant work plus the scan.

## What the replay measures

| Across the 14 original fixtures | Heap | Insertion |
| --- | ---: | ---: |
| Correct status, report and call sequence | 14 | 14 |
| Positive successes with one report scan | 8 | 8 |
| Refusals with the report unchanged | 3 | 3 |
| Zero-pair cases with no selector calls | 3 | 3 |
| Largest preflight work bound | 269,469 | 269,469 |
| Largest observed work | 9,033 | 17,549 |
| Peak cells including setup and report | 75 | 75 |
| Peak frames | 3 | 3 |

The [fixture binder](development.py) supplies raw words, input length for the pool header, initial report, tolerance, request and allocator allowance. It supplies no derived count or control decision. Work includes loading and cleanup. The pool budgets `n + 8` cells plus the fixture's entire allowance. The eight cover the input header, report with two initialized words, status, count and two destination headers. Only successful selectors consume result cells, exactly `p` each. Setup and the zero branch peak at `n + 5`. This convention counts named words as pool storage and private scan variables in the function frame. The original attempt used a different setup, so a change in total work cannot be attributed solely to scanning once.

The four additional cases cover the smaller counterexample, zero pairs with no result space, positive demand with no result space and a pool with 2⁸⁰ steps and 2⁸⁰ available result cells. The harness checks call order, grants and refunds, reports, preservation of the input, storage peaks, rejection with one fewer frame and identical public summaries between providers.

## Limits

The pool produces a live status word and the updated report. The trace observes status at disposal. V still lacks a reusable function that accepts all of these owners, runs the nested stream calls and returns a tagged result. The [store proof](../../V/Cursor.lean) covers report placement, and the [loan proof](../../V/Transfer.lean) covers resource transfer. The sorted ranks, pair arithmetic and final status are checked on fixtures. There is no end-to-end theorem for those values.

## Reproduce

Run from the repository root after `lake build`. The [recorded results](development.json) are separate from the sealed attempt.

```sh
python3 -B trials/03-parcel-audit/development.py .lake/build/bin/v > /tmp/parcel-development.json
diff -u trials/03-parcel-audit/development.json /tmp/parcel-development.json
```
