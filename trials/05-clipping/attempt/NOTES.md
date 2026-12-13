# Sensor stream clipping

The first `kit/v check` succeeded and produced no diagnostic. The corresponding trace matched the public example with readings clipped at both ends in one run.

The renderer inserts the raw words in arrival order and sizes the pool from the public limits. V computes the capped rank, skips selection when the rank is zero, and otherwise calls the two public selectors with fresh empty destinations. Each pass over a shortlist extracts its last word and then releases the shortlist. The clipping pass edits the input in place after both selections. It tracks the best run by updating only when the current run strictly exceeds the previous best. It transports the start and length in one word using base 128, then extracts the two named results with division and remainder in V. The public maximum of 64 makes both fields fit and leaves ample room in a 32-bit word. No additional assumptions or unsupported requirements were found.

## Budget

For a nonempty input and rank `r`, the work outside selector grants and their invocation ticks is at most `46*n + 6*r + 101` steps. Loading uses at most four steps per push, the two last-word passes cost `3*r + 5` each before pool overhead, and the clipping body costs `42*n + 26`. The bound includes named argument reads, scalar delivery and cleanup. Since `6*r <= 3*n + 3`, this fits the `96*n + 160` allowance. Empty input spends at most 85 steps. Each selector is charged its full public grant plus one invocation step in this analysis.

Input loading peaks at at most `3*n + 1` cells for nonempty input. Thereafter the input has capacity less than `2*n`, and just one shortlist with exact capacity `r` is live at a time. Later phases stay within `2*n + r + 6` cells, including headers and scalar handles. Empty input needs at most six cells. Calls are sequential and peak at three frames with selectors and one frame without them.

## Verification

All 76 cases passed both `check` and `trace`, covering every supported length, the maximum word, duplicates, equal bounds and tied runs. The sweep checked all five drop values and selector grants. The smallest checked step margin was 91, and maximum checked occupancy was 101 cells.

## Public sources

- `public/task.md`
- `public/harness.md`
- `public/API.md`
- `kit/README.md`
- `kit/docs/Ownership.md`
- `kit/docs/Resources.md`
- `kit/docs/ResourceFlow.md`
