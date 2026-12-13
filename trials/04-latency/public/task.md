# Trial 04 · Latency review · v1

An operations dashboard highlights the slowest requests in a measurement window. The reviewer sets a minimum latency and a target number of requests. Include every request tied at the final cutoff so that equal measurements receive equal treatment.

## Inputs

`render(inputs)` receives this JSON-compatible dictionary.

| Key | Value |
| --- | --- |
| `latencies` | An array of 0 to 64 unsigned V Words in acquisition order |
| `target` | An unsigned V Word giving the target number of requests |
| `minimum` | An unsigned V Word giving the minimum eligible latency |

Every input Word ranges from 0 to 4294967295 inclusive. Repeated values are valid.

## Behavior

Let `n` be the length of `latencies`. If `n` or `target` is zero, report a cutoff of zero and an empty list. Otherwise, use the public `largest` call once on the measured latencies to find the value at position `min(target, n)` in descending order, where the first position is 1. Count repeated values separately when determining that rank.

The cutoff is the greater of that ranked value and `minimum`. Report the zero-based index of every measured latency greater than or equal to the cutoff. Emit indices in acquisition order. A tie can produce more indices than the target, and the minimum can produce fewer or none.

The harness observes two named handles at their drops.

| Handle | Type | Final value |
| --- | --- | --- |
| `cutoff` | word | The cutoff described above |
| `flagged_indices` | array | The indices described above |

Each output handle must be dropped exactly once, and all other owners must be cleaned up.

## Worked examples

| Inputs | Observed outputs |
| --- | --- |
| `{"latencies":[17,4,17,22,8],"target":2,"minimum":10}` | `{"cutoff":17,"flagged_indices":[0,2,3]}` |
| `{"latencies":[11,36,24,42,30],"target":3,"minimum":35}` | `{"cutoff":35,"flagged_indices":[1,3]}` |
| `{"latencies":[19],"target":0,"minimum":25}` | `{"cutoff":0,"flagged_indices":[]}` |

## Resource ceilings

For every input, the full pool, including input loading and cleanup, must fit within these limits. The declared budgets may be smaller. The step ceiling includes the published shortlist grant and leaves room for the call tick.

| Resource | Maximum |
| --- | --- |
| Steps | `77*n*n + 113*n + 7 + 512*n + 1024` |
| Cells | `6*n + 32` |
| Frames | `16` |

There is no separate asymptotic requirement. Follow the submission and testing instructions in `harness.md`.
