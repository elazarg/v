# Sorted-array trial

The [first report](REPORT.md) records the frozen result. V passed all 246 cases for the three library entry points and all 64 interval counts. The 44 batch insertions failed to compile. The independent selector was a separate Sol session. Selection was blind to the project sources and feature list. The same main session implemented the solution and evaluated it.

## First development rerun

After recording the first result, we added one [batch rule](../../V/Batch.lean) for a read-only loop calling a void helper on a distinct mutable destination. The [same sealed translation](attempt/batch.vlib) then passed all 44 batch cases. [Development results](development.json) total **354/354**. These cases now serve as regression tests. The frozen score remains **310/354**.

The batch reserves room for the entire input before calling the child. A refusal leaves the destination unchanged. [Program.spare](../../V/Borrow.lean) guarantees a child starting with room cannot fail or resize. Each successful visit preserves the allocation and can add at most one word. In the [public client](attempt/batch.v), V spent 421 of the 1157 reserved body steps. The pool peaked at 13 cells, including both destination allocations during the resize, the input and both headers. Direct pricing needs two frames. Inline pricing needs one.

The inferred bound is `44*N*N + 11*N + 2` with `N = len(sorted_words) + len(incoming)`. We also measured the precision lost by reducing multiple lengths to a single size parameter. Two additional probes used a destination of repeated ones and incoming zeros.

| Destination length | Incoming length | Reserved | Spent |
| ---: | ---: | ---: | ---: |
| 47 | 0 | 97,715 | 2 |
| 0 | 47 | 97,715 | 46,955 |

## Separate lengths and logarithmic search

The next compiler revision uses the [same submission](attempt/bisect.vlib) with a new reservation formula. It still [passes 354/354](reservations.json). For a destination of length `d` and `m` additional words it sums `44*(d+i)+10` for `0 ≤ i < m`, adds two setup steps and charges `d` copies only if a resize is needed. For the two probes above, the new reservations are **2** and **48,036**. The largest batch reservation in the original cases fell from 180,930 to 41,312. The implementation and charges for those cases remained the same.

A [rewritten library](../../examples/library/search.vlib) now uses a binary partition search and direct unsigned comparisons. It also [passed 354/354](search.json). Both searches have the checked bound `4*bits(n) + 6`. The longest array in the search cases has 47 words. On these fixtures each search spent at most 30 steps, down from 1511. Maximum observed insertion work fell from 2028 to 806. The new client uses the same API. The new results are development evidence because we had already seen the test cases.

## Reusing a prepared slot

The [latest search replay](search-spare.json) matches 354/354 cases. A batch that preallocates space for all visits now quotes each helper with an available slot. For the original submission, this removes one possible copy per visit. The public client now reserves and spends 421 body steps. The 47-word probes reserve 2 and 46,955 steps. The single-size ceiling is `43*N*N + 11*N + 2`. The earlier reports retain their original grants.

## Replay

Run from the repository root. Python's standard library suffices to check the recorded fixtures. Regenerating the oracle requires CPython 3.14.4.

```sh
lake build
lake test
trial=trials/01-bisect
python3 -B "$trial/score.py" .lake/build/bin/v --search > /tmp/bisect-search.json
diff -u "$trial/search-spare.json" /tmp/bisect-search.json
python3 "$trial/task/reference.py" | cmp - "$trial/task/hidden.json"
```

The harness generates pools from the argument lists, calls the submitted V code and reads the traces. It checks the returned words, unchanged search inputs, refunds, invocation charges, total work and peak cells. It also tries a short grant and short frame limit for each admitted operation. The [first failure](first-check.txt), [sealed inputs](sealed.sha256), [original measurements](results.json) and [baseline hashes](before.json) remain separate from the development run.

The original executable and compressed source snapshot are kept locally in `.trial-cache/01-bisect/` outside version control. The following verifies the original result on this machine. A checkout elsewhere needs the same frozen binary to repeat this step.

```sh
python3 -B trials/01-bisect/score.py .trial-cache/01-bisect/v --verify-report
python3 -B trials/01-bisect/score.py .trial-cache/01-bisect/development-v --verify-development
```
