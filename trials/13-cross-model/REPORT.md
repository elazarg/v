# Trial 13 · Shaping a scatter-gather table

**The first submission passed 290 of 290 two-call schedules.** Claude Sonnet (`claude-sonnet-5-5`) set the [task](task.md) without V material. Claude Opus (`claude-opus-5-5`) wrote the [library](attempt-1.vlib) in one response from public documentation. It received no diagnostics, oracle, examples from the repository beyond the supplied docs, or human edits. The checker was frozen before the task was opened. See the [method and limitations](METHOD.md).

Both operations work on an initialized array of address and length pairs. They must preserve packet flags, respect address boundaries, handle malformed ranges and leave an odd trailing word alone. Splitting must leave **every word** intact when the expansion would overflow. Coalescing must clear vacated slots. Each input produces two schedules. Both calls share an array. The second schedule starts from the original data and reverses the operation order.

| Provider | Passed schedules | Resource check |
| --- | ---: | --- |
| [Unedited first submission](attempt-1.vlib) | 290/290 | Passed |
| [Zero-return control](control.vlib) | 26/290 | Passed |
| [Separate development implementation](development/table.vlib) | 290/290 | Passed |

Every schedule checks both intermediate and final data, returned words, capacity, credits and cleanup with one frame and zero free cells at each call. The 145 inputs include 49 targeted cases from the setter and 96 seeded additions. [All 11 mutations](results.json) were detected. Only two schedules detected splitting malformed descriptors. Three each detected wraparound adjacency and an oversized maximum. The cases test behavior on finite arrays, while the checker proves resource bounds for arbitrary lengths.

## What the author did

The split routine counts pieces without touching the table. It then walks descriptors and their pieces backward so that expansion cannot overwrite unread records. The two phases share one `repeat len(a)` loop. Each piece needs one counting visit and one writing visit. A fitting result has at most `floor(n/2)` pieces. The language checks the cost of that many permitted visits. Correct completion within them is an algorithmic obligation of the author. The merge routine clears each consumed record and writes the running result into the compacted prefix.

Both functions published `160*n + 128`. Replacing just the two declarations with `steps infer` after scoring gave `119*n + 63` for splitting and `105*n + 39` for coalescing. Both use a single frame. The independent solution has compact but difficult-to-audit names. For instance, `ph`, `dr` and `o` encode phase, signed direction by word wraparound and output offset. No language change was required. The [development solution](development/README.md) uses a different strategy and exposes a tradeoff between the checked bound and actual work.

This is evidence for fixed-buffer libraries and the usefulness of the public docs for an AI author. The trial does not test owning calls, allocator failure, human readability or the general functional correctness. The two models share a vendor. The task and oracle came from the same model, and the development author saw the oracle.

## Replay

From the repository root after `lake build` run

```sh
t=trials/13-cross-model
python3 -B "$t/score.py" .lake/build/bin/v "$t/attempt-1.vlib"
python3 -B "$t/development/compare.py" .lake/build/bin/v
```

The full `bash tests/replay.sh` checks the archived inputs, both scores and the development pricing comparison.
