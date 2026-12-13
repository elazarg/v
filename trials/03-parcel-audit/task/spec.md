# Parcel weight audit

Task ID `parcel-weight-audit-v1`

A packing supervisor wants to measure the imbalance between the lightest and heaviest parcels in a batch. Pair the lightest parcel with the heaviest, the second lightest with the second heaviest, and continue inward. Each parcel can appear in at most one pair.

Implement `audit_weights` for a read-only list `weights`, a requested pair limit `k`, a `tolerance`, and a caller-owned report with fields `over_limit` and `total_excess`. Weights, `k`, tolerance, and both report fields are unsigned 32-bit words.

For a list of length `n`, audit `p = min(k, floor(n / 2))` pairs. A pair’s width is its heavier weight minus its lighter weight. The new report fields are:

- `over_limit` is the number of widths strictly greater than tolerance.
- `total_excess` is the sum of `width - tolerance` over those pairs, capped at 4,294,967,295.

Return `ok` when the report is ready. For `p = 0`, set both fields to zero and return `ok` with no allocation.

## Shortlist calls

For positive `p`, call `smallest(low, weights, p)` and then `largest(high, weights, p)` on separate, fresh empty destination arrays. Each takes a mutable destination, a read-only list, and a word count. They select `min(count, n)` words and retain duplicates. `smallest` orders the result ascending, and `largest` orders it descending. Pair elements at the same position in the two results. Equal weights still represent distinct parcels in the sorted ranks.

Each call reserves its destination cells in one allocation up front. If fewer than `min(count, n)` cells are free, it refuses and preserves its destination. Cells held by the first result are still reserved during the second call. If either call refuses, stop and return `refused`, preserving both original report fields. Replace both fields after both calls succeed and the entire report has been computed.

Each shortlist call has a body grant of `77*n*n + 113*n + 7` work units and three frames. A refusal spends at most three work units. Beyond the two calls, the audit uses `O(p + 1)` work and `O(1)` auxiliary words. The two results hold at most `2*p` auxiliary array cells. The calls run sequentially, for an overall work bound of `O(n*n + p + 1)` and auxiliary storage bound of `O(p + 1)` words with constant frame depth.

## Fixture schema

Each JSON input object has the following fields.

| Field | Type | Meaning |
| --- | --- | --- |
| `weights` | Array of unsigned 32-bit integers | Read-only parcel weights in arrival order |
| `k` | Unsigned 32-bit integer | Requested pair limit |
| `tolerance` | Unsigned 32-bit integer | Maximum width accepted without excess |
| `free_cells` | Nonnegative integer | Initial allocator capacity with the input list and caller-owned report already present |
| `initial_report` | Array of two unsigned 32-bit integers | Original `[over_limit, total_excess]` |

The expected JSON object has a `status` string (`ok` or `refused`) and a `report` array containing the two final unsigned words in the same order.

## Visible examples

```json
[
  {
    "input": {
      "weights": [30, 4, 18, 4, 10, 21, 12],
      "k": 3,
      "tolerance": 10,
      "free_cells": 6,
      "initial_report": [91, 42]
    },
    "expected": {"status": "ok", "report": [2, 23]}
  },
  {
    "input": {
      "weights": [30, 4, 18, 4, 10, 21, 12],
      "k": 3,
      "tolerance": 10,
      "free_cells": 5,
      "initial_report": [91, 42]
    },
    "expected": {"status": "refused", "report": [91, 42]}
  }
]
```

In the first example the pair widths are 26, 17, and 8. In the second, the first call reserves three cells and the allocator has two left when the second call requests three.
