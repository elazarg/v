# Trial 05 · Sensor stream clipping

**The first submission passed 22 of 22 hidden cases with each provider.** All 22 pairs of preflight summaries agreed. The frozen compiler, providers and client remained unchanged. A [separate sweep](probes.json) passed 260 of 260 cases per provider.

## The draw

After the latency task, a fresh author proposed [four multi-stage applications](proposals.txt). The [precommitted draw](draw.py) selected the first line. The author sealed the [problem](public/task.md), [oracle](hidden/reference.py) and [fixtures](hidden/cases.json) before a separate implementer saw the problem. The [plan](plan.md) and [schedule](schedule.md) describe the shared-machine isolation and allowed materials. This is a repeatable draw within a selected class of tasks. It cannot establish how often V will succeed on arbitrary libraries.

The first compiler check succeeded according to the [implementation notes](attempt/NOTES.md). The implementer sealed the submission in a little over two minutes of the ten-minute allowance. The evaluator hashed it before opening the hidden cases and verified the freeze before archiving. The [scorer](score.py) is byte-identical to trial 04.

## What the client did

For a nonempty window the [V program](attempt/client.v.in) clamps the requested tail rank to the interval from one through the rounded-up half length. It calls both public selectors on the original samples. It takes the last result of each shortlist, freeing the first before allocating the second. The [Python loader](attempt/client.py) substitutes literals in input order and computes only the pool limits from the public length.

A single in-place pass clips each sample. It extends the current run when the replacement differs from the original, even if consecutive replacements hit opposite bounds. Updating the best end only on strict improvement keeps the earliest tied run. For example, the first two readings of `[0,12,3,11,10,1,7,8]` at rank two become `[1,11]`. Those changes form a single run of length two.

The helper returns `128 * start + length`. The pool recovers the fields by division and a second helper computes the remainder. Both fields fit because the public maximum length is 64. The encoding is valid for this task and illustrates the friction of a one-word return interface. An unconstrained library would need a different representation.

## Results

| Held-out measurement | Heap | Insertion |
| --- | ---: | ---: |
| Admitted, correct and cleaned up | 22/22 | 22/22 |
| Selector counts, ranks and grants correct | 22/22 | 22/22 |
| Largest checked work bound | 648,379 | 648,379 |
| Largest actual work | 20,633 | 56,723 |
| Peak cells | 101 | 101 |
| Maximum frames | 3 | 3 |

The [individual receipts](results.json) record all five outputs, command budgets and charges. The [independent checks](boundaries.py) verify each selector's entry grant and rank and the empty path's lack of selector calls. They also check the work formula on every fixture. The public ordering and exact output lengths are behavioral assumptions tested here. Lean proves resource coverage for the checked code.

For positive length `n` and rank `r`, the two public grants plus invocation ticks total `2*(77*n*n + 113*n + 8)`. The additional work is the cost of loading plus `42*n + 6*r + 101`. The two last-element passes each cost `3*r + 5`. Clipping costs `42*n + 26`. The other terms include the fixed helpers, argument reads, delivery, branch and cleanup. Doubling during pushes costs at most `4*n` including copies, and `6*r <= 3*n + 3`, so the remainder fits `96*n + 160`. The empty path needs 85 steps. The input occupies less than twice its length in capacity for positive lengths. Only one rank-sized shortlist is live at once. Even the overlap during input resizing fits the cell budget. These bounds establish linear extra work and storage with constant frame depth in the abstract model.

## Separate probes

The [development sweep](probe.py) uses counts of strict comparisons as its order-statistic oracle. It covers every length from 0 through 64 with four patterns, including mixed tails, duplicates and zero and maximum rank requests. The [boundary replay](boundaries.json) on a 64-reading case succeeds at 648,379 steps, 101 cells and three frames. Removing one unit of any of the three resources caused both check and trace to reject the program with each provider.

The client composes pool calls and array helpers. It provides no evidence about author-defined suspension, cancellation policies or public contracts for separate owners.

## Replay

From the repository root after building V, run the following commands.

```sh
python3 -B trials/05-clipping/score.py .lake/build/bin/v
python3 -B trials/05-clipping/boundaries.py .lake/build/bin/v
python3 -B trials/05-clipping/probe.py .lake/build/bin/v
```

Use the [baseline](before.json) to identify the original compiler and source inputs. The archived wrapper records the view supplied to the implementer. The staged compiler and dependencies are omitted. The replay scripts accept the CLI directly. Changes after archiving count as development replays.
