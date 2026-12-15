# Pricing one visit at a time

This [implementation](table.vlib) was written with the oracle visible in a separate development exercise. It uses the same frozen compiler and limit as the independent trial. All 290 schedules passed, including the intermediate array and both returned words. Run the [example](example.v) from the repository root.

```sh
.lake/build/bin/v trace trials/13-cross-model/development/example.v
python3 -B trials/13-cross-model/development/compare.py .lake/build/bin/v
```

The split operation first counts the pieces, then moves the live prefix right by the exact expansion and fills the gap from the left. It checks fit before making any edits. For a table of `n` words, at most `floor(n/2)` input records and as many output pieces can fit. So a loop with `n` visits can load a record on one visit and account for each of its pieces on separate visits. Exhausting the limit with a partial descriptor signals overflow. In the write pass the remaining output always needs at least one slot per unread input record, so writes cannot overtake the shifted source.

The merge operation compacts to the left, then clears only the vacated slots. Both operations test the last **included** address. Its wrapping below the start identifies malformed ranges and keeps a valid range ending at 2³² distinguishable from a wrapped one.

## The more expensive implementation gets the cheaper quote

The [comparison](compare.py) removes two `next;` instructions, one in each split pass. This lets a visit load and then immediately process the first piece. The eight-word sample yields identical buffers and results.

| Split on that sample | Inferred body ceiling | Reserved | Spent |
| --- | --- | ---: | ---: |
| Load and process on one visit | `181*n + 57` | 1,505 | 519 |
| Load or process on each visit | `141*n + 57` | 1,185 | 529 |

The checker multiplies the most expensive path by the visit limit. Separate visits let it take the larger of loading and processing. The fused loop pays for both in every iteration of the estimate. Only the second estimate fits `160*n + 128`. The merge estimate is `101*n + 37` in both cases. The first development attempt omitted a redundant residual-count check in the fused loop and inferred `181*n + 55`. The replay keeps the check identical in both versions.

A useful next test would let an author prove a bound on visits that load new records and spend that allowance across a loop. A successful annotation should keep the faster source and should reject an allowance that is one record too small. This experiment gives no general ordering of actual execution costs and proves no functional equivalence of these algorithms.

## Follow-up with a checked progress annotation

[The new implementation](amortized.vlib) keeps loading and processing in the same visit. The first pass uses `repeat len(a) prove { amortize end by 2; }`. Every visit reaching `next;` has checked the last word of a two-word slot and advanced `end` by two. The [pricing proof](../../../docs/Resources.md#amortized-visits) therefore charges for at most half as many advances as words and one possible final break. The other passes use ordinary inference.

The [comparison](compare.py) removes just the proof and rechecks the same code. On the eight-word example the split operation has the following receipts.

| Version | Inferred ceiling | Reserved | Spent | Fits the published ceiling |
| --- | --- | ---: | ---: | --- |
| Guarded, proof omitted | `181*n + 57` | 1,505 | 517 | No |
| Guarded, proof present | `144*n + 92` | 1,244 | 517 | Yes |

Two executable edits distinguish both rows from the original fused loop above. First, the checker rejects that loop with the annotation alone. Beyond the trial's size domain, an array can have enough words for a successful probe even when adding two to a cursor wraps. The new loop explicitly handles that case as overflow. The guard costs twelve steps across three advances on this example. Second, two zero tests use the nonzero arm with an empty body, saving fourteen steps across seven tests. This remaining difference between equivalent spellings deserves attention. Only the proof clause is free.

All 290 development schedules passed against the original private answers. The frozen independent result is unchanged. [Negative tests](../../../tests/visit_budget.py) reject an overstated stride, a missing range or index check, and a cursor overwritten by a load.

## Boundary, length and export regressions

Run the [regression](regression.py) from the repository root after `lake build`.

```sh
python3 -B trials/13-cross-model/development/regression.py .lake/build/bin/v
```

The 50 new schedules cover boundaries near 2¹⁶ and 2¹⁷, ranges touching the end of the 32-bit address space, and arrays up to 513 words. The original scorer checks resource receipts and compares returned words and both arrays with the oracle. The archived submission, `table.vlib` and `amortized.vlib` each passed 50 of 50 schedules and expose exactly `opA` and `opB` in `v check`.

The replay makes both mutations in temporary copies of the archived submission. Truncating the merge boundary to 16 bits passes all 290 archived schedules and 33 of the 50 new schedules. The extra-export mutation passes the resource and behavior checks and fails the public interface check.
