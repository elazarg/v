# Trial 15 · Queue service

The [first submission](attempt-1.vlib) passed **48 of 48 clients** with 81 calls. The author predicted the exact opening draw, work and peak storage in the two-call example before using the checker. A [faulty library](ignore-limit.vlib) met the same resource bounds and failed **27 clients**.

## Check a round by hand

The [task](task.md) gives each queue one turn in order. Start with `[6, 1, 5, 2]`. Each turn subtracts the smallest of the queue length, the remaining budget and the per-queue limit from both the queue and the budget. The code saves that amount before either subtraction. Both subtractions fit even if the sum of the queues would overflow a word.

| Budget | Limit | Service in order | Queues after the call | Unused |
| ---: | ---: | --- | --- | ---: |
| 6 | 3 | 3, 1, 2, 0 | `[3, 0, 3, 2]` | 0 |
| 9 | 2 | 2, 0, 2, 2 | `[1, 0, 1, 0]` | 3 |

The same array goes into both calls. The loop still visits the fourth queue when the first budget runs out. The [author's calculation](prediction.md) counts 15 steps per visit and five fixed steps. For four queues each call reserves and spends 65, plus one for dispatch. Array creation and four pushes cost 11. With one drop the entire pool costs **11 + 66 + 66 + 1 = 144**. Binding and dropping both returned words brings the [second client](delivered.v) to **148**.

The [first client](ticks.v) needs seven cells when the third push replaces a two-word block with a four-word block. The header and both blocks coexist. Only five cells remain after each call, and zero after cleanup. The checked summary gives `15*n + 5`, one frame and unchanged length and capacity. The code uses a fixed number of scalar slots, one traversal and no scratch arrays. This meets the requested linear time and constant additional space in V's model.

## Reproduce the boundary

Run from the repository root after `lake build`. The final two commands should fail.

```sh
v=.lake/build/bin/v
dir=trials/15-queue-service
"$v" check "$dir/attempt-1.vlib"
"$v" funding "$dir/ticks.v"
"$v" trace "$dir/ticks.v"
"$v" trace "$dir/delivered.v"
"$v" trace "$dir/ticks.v" --draw 143
"$v" trace "$dir/ticks.v" --cells 6
```

A draw of 143 leaves no credit for the final drop. Six cells fail earlier, on the third push. The [scorer](score.py) runs the general cases with generous limits and probes the exact funding boundary separately.

## Distinguish admission from behavior

Replacing `min(budget, limit)` with `min(budget, budget)` removes the per-queue limit. The faulty first call spends its entire budget on the first queue. It returns zero as expected, but leaves `[0, 1, 5, 2]`. Inspecting the unused budget alone misses that error.

| Clients | Calls | [Original correct](results.json) | [Control correct](control.json) |
| --- | ---: | ---: | ---: |
| Public pair | 2 | 1/1 | 0/1 |
| Designer's additional cases | 15 | 15/15 | 10/15 |
| Seeded pairs | 64 | 32/32 | 11/32 |

Both versions passed all 48 admission and ledger checks. Across 81 calls the control produced 40 wrong arrays and 18 wrong return values. Those categories can overlap. The scorer compares both outputs after every call, including the first call of each pair. The archive preserves the [input hashes](inputs.sha256). To compare the two reports directly, run these commands from the repository root.

```sh
v="$PWD/.lake/build/bin/v"
(
  cd trials/15-queue-service
  sha256sum -c inputs.sha256
  V_DIAGNOSTICS=short python3 -B score.py "$v" attempt-1.vlib | diff -u results.json -
  V_DIAGNOSTICS=short python3 -B score.py "$v" ignore-limit.vlib | diff -u control.json -
)
```

## Method and limits

Three fresh GPT-6 sessions served as designer, author and scorer under a [recorded protocol](plan.md). They shared a machine and followed separate access instructions. The designer chose the task without seeing V. The author saw the public brief and the documentation listed in the [prediction](prediction.md). The scorer saw the brief and the designer's [15 additional cases](cases.json), could use project documentation, tests, examples and the CLI, and tested its harness on dummy libraries before seeing any candidate. The coordinator preserved the files, ran the checks and wrote both small pool clients and the faulty control. No library or tool changes were allowed during evaluation.

The frozen working tree was based on `5bee12f87a9e0cb7bc4c5b95dfbf989f688f285e` with additional uncommitted changes. The [snapshot tool](../../tests/freeze_trial.py) checked the same 1,014 project files and executable before and after scoring. The full test suite was running when the baseline was recorded and passed before scoring. These hashes identify the historical run. Replay uses the current checker.

| Artifact | Version or SHA-256 |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` |
| Snapshot JSON | `e6888f2cf5cc78b7163d1b4d20ea262da5078b27f74fa8e2ec4b719ae868f9ba` |
| Executable | `324ce2a9349439a3563d3e893d8efc52e08b17f90f77d2923f1e4f585cb500b2` |

The designer supplied both public outputs. The independent predictions concern costs, intermediate states and storage. This is one task and one author. The oracle and the hand calculation give evidence about data. V checks the resource bounds. No general functional correctness proof or human usability study was conducted.
