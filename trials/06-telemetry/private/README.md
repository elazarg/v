# Telemetry replay with private word cells

This development replay uses the original [owning interface](../public/harness.md), raw readings, and [resource limits](../public/task.md) with V's new `save` and `take` statements. The [library](session.vlib) uses the caller's array directly. Two private cells owned by `Session` hold the next unread position and a pending marked value. The [sealed trial](../REPORT.md) records the earlier attempts.

## Session invariant

Only the library can construct `Session`. After open or tick, the position is the length of the consumed prefix. Pending is zero when that prefix is empty or ends in a normal reading or gap. Otherwise it holds the previous reading's original value plus the marker bit. The array contains the required output for immediate close at that prefix. A singleton stays unmarked, and a high reading of zero has a nonzero pending value.

Each tick checks whether the position is initialized. On a hit it loads just that position. A gap command exceeds every original reading and clears the pending value just as a normal reading does. When both the current and previous readings are high, the helper writes the marked current value and writes the saved value to the predecessor. The predecessor necessarily exists. In a longer run its write repeats the marked value already there. Tick saves the current marked value whenever the reading is high. The position advances once on a hit, so it stays within the task's 32-reading limit. At exhaustion the array and the two saved values are preserved.

Open saves two zero words. Each tick releases the old cells with `take` before allocating their replacements with `save`. The allocation prepays the two later releases. Close releases both cells and returns the array, which already has the right contents even when its consumed prefix ends in a singleton.

## Verification

The public `prove` clauses check these limits, including dispatch. Extra cells here are measured relative to the input owner of each call. A live session already holds two cells and two prepaid credits.

| Operation | Fresh grant | Extra cells relative to entry | Frames |
| --- | ---: | ---: | ---: |
| `openSession` | 8 | 2 | 1 |
| `tick` | 59 | 0 | 2 |
| `closeSession` | 2 | 0 | 1 |

V also checks that each load and store uses an initialized position. The source bounds the number and location of those accesses. The position probe reads no samples, `readAndMark` has one load of the unread position, and its two guarded stores target that position and its predecessor. Open and close contain no array accesses.

The [replay](replay.py) uses the original loader and scorer on all 20 sealed endpoints and all 238 associated prefixes including those endpoints. It checks prefix expectations against both reference functions, compares changes across adjacent prefixes, and verifies settlement and original resource limits. `trace-index` records each indexed access by call. The replay checks those events against the expected loads and stores, including same-value stores in longer runs. The space test admits a two-reading session with exactly two cells beyond its array and rejects admission with room for just one private cell. The [new report](results-progress.json) retains the [earlier measurements](results.json). Only the progress diagnostics changed. Opening requires two free cells. Tick now has a proof of progress even in a full pool.

Run from the project root after building V.

```sh
python3 -B trials/06-telemetry/private/replay.py .lake/build/bin/v | diff -u trials/06-telemetry/private/results-progress.json -
```
