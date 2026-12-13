# Sensor stream clipping, version 1

The input dictionary has two keys.

- `samples` is an array of 0 to 64 unsigned 32-bit words in arrival order. All values, including 0 and 4294967295, are valid readings.
- `tail` is an unsigned 32-bit word requesting a one-based rank from each end of the value distribution.

For a nonempty stream of length `n`, use rank `r = min(max(tail, 1), ceil(n/2))`. The lower bound is the `r`-th smallest sample and the upper bound is the `r`-th largest sample, counting duplicates. Capping the rank keeps the bounds ordered even when the requested tails would overlap. Call both public shortlist functions on the original samples with empty destinations and this rank. Use the last result of `smallest` as the lower bound and the last result of `largest` as the upper bound. For an empty stream use zero for both bounds and skip both calls.

Produce the clipped stream in arrival order. Replace each sample strictly below the lower bound with the lower bound, and each sample strictly above the upper bound with the upper bound. Report the longest consecutive run of positions whose values changed, even if the run contains samples clipped at opposite ends. Report the earliest start when runs tie. If no value changed, report start `n` and length zero.

The harness observes these output handles at their drops.

| Handle | Type | Value |
| --- | --- | --- |
| `clipped` | array | Clipped samples in arrival order |
| `lower` | word | Lower bound |
| `upper` | word | Upper bound |
| `run_start` | word | Zero-based start of the reported run, or `n` |
| `run_length` | word | Length of the reported run |

## Whole-pool limits

For every case use at most the following limits. They cover the full program, including input setup, both library call grants and their call ticks, output production, and all cleanup.

- Steps: `2 * (77*n*n + 113*n + 8) + 96*n + 160`.
- Cells: `2*n + 2*ceil(n/2) + 32`.
- Frames: `8`.

Outside the selector calls the algorithm must use O(n + 1) steps, including loading and cleanup. The whole pool must use O(n + 1) cells and O(1) frames. The budgets depend only on the length of the input array.

## Worked examples

- For `{"samples":[0,12,3,11,10,1,7,8],"tail":2}`, the bounds are 1 and 11. The outputs are `{"clipped":[1,11,3,11,10,1,7,8],"lower":1,"upper":11,"run_start":0,"run_length":2}`.
- For `{"samples":[2,10,6,2,10],"tail":4294967295}`, the adjusted rank is 3, both bounds are 6, and the two runs of changed samples have length 2. The outputs are `{"clipped":[6,6,6,6,6],"lower":6,"upper":6,"run_start":0,"run_length":2}`.
- For `{"samples":[0,4294967295],"tail":0}`, the outputs are `{"clipped":[0,4294967295],"lower":0,"upper":4294967295,"run_start":2,"run_length":0}`.
