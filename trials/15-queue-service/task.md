# Queue service round · version 1.0

A controller serves several work queues from a finite pool of 32-bit words. It runs one round per tick and keeps the queue lengths for the next tick. Provide one reusable public operation with the following argument order.

`serve(pending, budget, limit) → unused`

The first argument is the array to update. All entries, both scalar arguments and the result are unsigned 32-bit words. Each entry counts the jobs waiting in a separate queue.

Queues have priority in increasing index order. Each queue gets one turn per call and receives as much service as possible, bounded by its waiting jobs, the remaining total budget and the per-queue limit. Each job served costs one unit of budget. The updated array gives the jobs still waiting in each queue, with the same length and order. Return the unused budget. Every call starts again at the first queue with the supplied budget and limit.

An empty array or a zero limit leaves the entire budget unused. Zero budget leaves all queues unchanged. All word values through 4294967295 are valid, even when the total jobs exceed that value. Counts never wrap.

For an array of length n, use O(n + 1) worst-case work and O(1) additional live words, including scratch storage. Repeated calls must not accumulate storage.

## Two ticks

| Call | Updated pending | Returned unused |
| --- | --- | --- |
| `serve([6, 1, 5, 2], 6, 3)` | `[3, 0, 3, 2]` | 0 |
| `serve(pending, 9, 2)` on that same array | `[1, 0, 1, 0]` | 3 |

Before running these ticks, use the public cost rules to predict the array and return value after each call, the costs for each call and the pair, and what storage remains live after each call and after final cleanup. State any assumptions about setup and cleanup.
