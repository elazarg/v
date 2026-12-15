# Weighted histogram

A fresh library author wrote the [function](histogram.vlib) and [pool](histogram.v) in a separate temporary directory. Both passed on the first attempt. These are the unedited source files. This was a guided usability check. The task came from the implementing team and the author was told about the new fixed-reader forms. The author could read the previous public docs and examples, including saturating addition, but could not inspect the compiler, its tests or the other new examples.

## Task

For every pair of words in the common prefix of the IDs and amounts, add the amount to its bucket. Saturate at the largest word. Ignore IDs outside the initialized totals. Return the number of accepted pairs, including valid zero increments. Use a pure helper, one frame, zero growth and at most `60*n + 24` steps. Input lengths fit in a word. The size `n` sums the destination length and both reader lengths.

## Results

V inferred `35*n + 14` steps, one frame and no growth. The first submission used the reader-based loop limit, a break from a missed position and a bare pool call that displays the returned word. The author had to infer how the latter two forms interact with the new loans.

| Reader lengths | Accepted | Body grant | Body work | Refund |
| --- | ---: | ---: | ---: | ---: |
| 6 and 5 | 4 | 539 | 172 | 367 |
| 1 and 2 | 1 | 259 | 49 | 210 |
| 0 and 1 | 0 | 189 | 17 | 172 |

Each dispatch costs one more. The pool spends 303 steps in total. The same author then wrote a Python reference and compared six fixed cases and 150 generated cases using seed 1031. All 156 passed, including 34 that supply one handle to both readers. The data comparisons cover the returned count, destination and restored readers. The checker proves the resource bound. It does not prove histogram semantics.

## Replay

From the repository root, run the following commands.

```sh
lake build
.lake/build/bin/v check trials/11-histogram/histogram.vlib
.lake/build/bin/v trace trials/11-histogram/histogram.v
python3 -B trials/11-histogram/replay.py .lake/build/bin/v
```

The archived trials script also runs this replay. The original checker was an in-progress build. The replay exercises the current checkout. No independent task selection, blind scoring or human usability study is claimed.
