# Can a V library define a resumable traversal?

**Partial in both attempts.** Each implementation got every returned array right and released every owner. Neither met the whole [specification](public/task.md). The first looks like a pass if one only examines receipts.

## Experiment

This was a directed test of ownership after the independent [clipping draw](../05-clipping/REPORT.md). On 13 December 2026 we froze [V](before.json) and the [interface](public/harness.md). A fresh Sol 6.2 session chose the application and supplied the task, reference and 20 hidden fixtures. A second fresh Sol 6.2 session received the public materials at about 21:12 UTC. The submission was sealed by 21:19:03, within ten minutes. The evaluator supplied no implementation hints and checked the freeze again after scoring. The [plan](plan.md) records the limits of isolation on the shared machine.

The SHA-256 of the [task manifest](task.sha256) before disclosure was `a4dfc4d5aad6d9cb84e1fe5d0e1687acbe7b2f8eba0b17d34dc8831b99dc45ed`. The [submission manifest](submission.sha256) hashed to `d6f7b0a86af37cccb9bb5d6fc75d1788dc6a2de25e93cc0d28ba8b13796aa076`. The [loader](load.py) supplies raw readings and commands in order. The [scorer](score.py) checks the author's expected arrays independently using adjacent pairs. Neither implementation sees future commands.

A library owns up to 32 readings. Each call supplies a new threshold or a gap. A high reading earns a mark only when an adjacent high reading confirms it. The caller may stop after any prefix, leaving unread data and isolated highs untouched. A tick may read only the next reading and may write that slot and its predecessor. No scan is allowed on open or close. All three operations require constant work.

## Results

| Hidden measurement | [Library only](attempt/session.vlib) | [Built-in walk allowed](attempt/with-walk/session.vlib) |
| --- | ---: | ---: |
| Admitted | 20/20 | 20/20 |
| Correct array | 20/20 | 20/20 |
| Clean release | 20/20 | 20/20 |
| All numeric limits met | 20/20 | 5/20 |
| Largest open / tick / close grant observed | 2 / 253 / 97 | 5 / 16 / 1,746 |
| Peak extra cells / held credits / frames | 0 / 0 / 2 | 1 / 1 / 3 |
| Source review | Rereads consumed slots | Scans at close |

The limits were 128 / 256 / 128 fresh credits per call, 16 extra cells, 64 held credits and eight frames. The [receipts](results.json) give observed maxima on these fixtures. The field `all_observations` covers executable checks only. The [implementer's notes](attempt/NOTES.md) report a larger 124-credit close in a separate sweep. Even the primary public grant for tick is `39*capacity + 59`. The hidden measurements do not establish a constant public bound.

**A concrete forbidden read.** In `end_on_normal`, the readings start with 1, 5, 11 and the thresholds with 1, 5, 12. On tick three, [visit2](attempt/session.vlib#L506) loads 11 and then loads slots one and zero to decide whether to undo a tentative mark. Both earlier reads violate the rule. The client uses 33 private position tags and separate constant-offset helpers. It encodes a single checked access as a descent that always breaks on its first visit. That approach works for a bounded list of positions but scales the source with the task limit.

**A concrete forbidden scan.** The [comparison](attempt/with-walk/session.vlib#L50) tentatively marks all highs. For longer prefixes, closing calls 32 helpers to remove singletons. It needs 655 credits even for `confirm_on_second` with just two ticks. Fifteen fixtures exceed 128. Unrolling the scan still visits the log.

## What must survive suspension?

On readings `[9, 6]`, the [prefix experiment](contrast.json) gives the same results for both implementations.

| First threshold | Close now | Supply threshold 6, then close |
| --- | --- | --- |
| 9 | [9, 6] | [2147483657, 2147483654] |
| 10 | [9, 6] | [9, 6] |

Immediate outputs agree. The same continuation distinguishes the sessions. The [settlement example](../../docs/Ownership.md#settlement-and-the-next-request) exposes a similar distinction through the location of spare capacity.

In Lean, [Walk.visited_stable](../../V/OwnerObservations.lean) proves that one more built-in advance followed by cancellation cannot change a previously visited slot, even if the edit changes. It rules out implementing this observation by simple advance and immediate cancel alone. It says nothing about every possible library encoding. The [fixed loan](../../V/LinearLoan.lean) discards a helper's scalar result. Owner [word expressions](../../V/LinearCount.lean) can read lengths, and [walk steps](../../V/LinearWalk.lean) expose progress or exhaustion. None of those operations directly saves a reading in a private scalar field for the next call.

A development target is a private position and an optional pending marked word. Delay writing the first high. If the next reading is high, write the saved marked value to the predecessor and mark the current slot. Retain the current marked value for the next tick. A normal reading or gap clears the pending word. Exhaustion changes nothing. Close discards the private state. This needs the value to write back, beyond a flag saying that a high occurred. Test metered private words, scalar results from fixed loans and checked indexed reads and writes on another unrelated algorithm before choosing new syntax. Keep the invariant and cleanup policy in the library.

## Replay

Run from the project root after `lake build`. The archived `kit/v` records the disclosure wrapper. Reproduce the evaluation with the built CLI.

```sh
python3 -B trials/06-telemetry/score.py .lake/build/bin/v | diff -u trials/06-telemetry/results.json -
python3 -B trials/06-telemetry/contrast.py .lake/build/bin/v | diff -u trials/06-telemetry/contrast.json -
```

These commands reproduce the observed successes and failures. The read and scan restrictions still require the source review above.
