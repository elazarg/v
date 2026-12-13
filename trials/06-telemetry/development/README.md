# Interrupted telemetry with two leading words

**Development control with a changed interface. The [original trial](../REPORT.md) remains partial.** The [library](session.vlib) uses ordinary fixed loans, an opaque owner, prefix writes and checked indices. It needs two initialized words before the readings. The caller supplies them and gets them back cleared. The original task supplied the readings alone.

## What survives a pause

The first word names the next unread slot, initially two. The second is zero after a gap or normal reading. After a high reading it contains the original value plus the marker bit. That encoding distinguishes a high reading of zero from the absence of a candidate.

On a live step the library reads one new sample. The first high in a run stays unmarked until the next reading confirms it. On two adjacent highs the library marks the current sample and writes the saved marked value to the preceding slot. A longer run can repeat the preceding write harmlessly. The predecessor is never read back. A gap exceeds every possible unmarked reading and therefore behaves like a normal reading. Each live step advances the cursor once. Within the task's length limit it cannot wrap. At exhaustion, the cursor and pending value stay unchanged. Close clears both state words. No pending singleton needs repair.

The access argument above comes from reading the code. V checks the index at each access and proves the resource clauses. It does not count reads separately or prove the alarm algorithm correct.

## Results

The [replay](replay.py) uses the sealed fixture inputs, the independent scoring oracle and the original receipt checks. It compares the whole array including both cleared state words. All 20 endpoints and **238 prefix runs including those endpoints** matched and cleaned up. Repeated prefixes count once per fixture. The [measurements](results.json) include the following grants, which are also the verified upper bounds.

| Operation | Grant | Frames | Extra cells above the loaded layout |
| --- | ---: | ---: | ---: |
| Open | 9 | 1 | 0 |
| Tick | 82 | 2 | 0 |
| Close | 9 | 1 | 0 |

The last column can hide a cost. The replay separately measures occupied cells just before open for both layouts at every input length from zero through 32. With five readings, both layouts already use eight capacity slots. With 31 or 32 readings the ordinary array has capacity 32 and the augmented array has capacity 64. Three endpoint cases therefore exceed the original 16-cell allowance by 16 cells before the first tick. These measurements exclude temporary overlap while loading the input.

This identifies a concrete use for separately metered private words. Keep the caller's data layout and avoid resizing its array just to store a cursor and a pending value.

Run from the project root after building V.

```sh
python3 -B trials/06-telemetry/development/replay.py .lake/build/bin/v | diff -u trials/06-telemetry/development/results.json -
```
