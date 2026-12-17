# V pilot 2 · The label press

An author working from a [brief](design/Brief.md), the
[generated public interface](design/Interface.txt) and public guides
submitted a [client](author/client.v) and [prediction](author/Prediction.md)
on the first attempt. The [scorer](score/Assessment.md) accepted the
source and arithmetic. All [26 automated checks](score/first.txt) passed.

| Resource | Hand calculation | Portable estimate | Submitted limit |
| --- | ---: | ---: | ---: |
| Steps | 108 | 108 | 128 |
| Cells | 33 | 33 | 40 |
| Frames | 2 | 2 | 2 |

The handwritten bound matched the checker for each resource before
rounding. The submitted limits were 1.19, 1.21 and 1 times the portable
estimate. The first pilot allowed about 27 times its estimated cell
count. The two tasks, interfaces and public guides differ, so this
comparison cannot establish why the second prediction was closer.

## A storage refusal changes the serial

At 40 cells and every larger size both intended providers print both
pairs, leaving serial 19. At 12 cells the second reservation requires
a six-cell block and has three free cells. The author correctly predicted
a seven-step grant and a two-step debit on refusal. Releasing the manifest
frees three more cells. The client checks its successor's public quote,
then retries with an increased stride and finishes at serial 20. The
prediction at 12 cells is for that single size.

All three implementations have byte-identical public listings. All six
directed replacement checks pass. The [faulty provider](design/faulty.vlib)
prints the updated serial too early. It passes the portable budget, yet
both relinks to it fail the exact data promise at 40 cells. The
[interface](design/Interface.txt) specifies sizes, progress and prices.
The [brief](design/Brief.md) supplies additional behavior, including which
words get printed and what survives a refusal.

## Protocol and replay

The checker and guides correspond to revision `2d91e0f`. The coordinator
recorded their [hashes](FREEZE.sha256), including the local executable.
The designer checked the exercise during preparation. The
[design files](design/PROVIDERS.sha256) and
[scoring rules and program](score/FROZEN.sha256) were frozen before the
author started. The designer, scorer and author used separate contexts
of the same model family. The author had instructions to read only the
public materials, use no evaluator and freeze the
[first submission](author/FIRST.sha256) before receiving feedback.
These were instructions in a shared workspace. There was no external
timestamp or filesystem isolation.

From this directory after building the checker, run

```sh
python3 -B score/replay.py ../../.lake/build/bin/v
```

The scorer verifies the design, scoring files and submission digests.
It prints the checker digest and whether it matches the original local
build. Other builds can replay the behavior. The first run remains in
`score/first.txt`. The written prediction and the source-level parts of
the rubric also require [manual review](score/Criteria.md).

For the original guides, use the versions of `docs/{Modules,Pool,Portable,Postconditions,Prices,Resumption}.md`
at that revision. This single exercise gives evidence about one author's
use of a resumable owner. It does not establish general author success
rates or data equivalence of conforming providers.
