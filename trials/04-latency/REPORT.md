# Trial 04 · Latency review

**First submission passed all 18 held-out cases with both providers.** The same client met every declared step, cell and frame ceiling. The 18 pairs of pool preflight summaries were identical. The first compiler check succeeded according to the [implementer's notes](attempt/NOTES.md). No changes to V, the library, or the submitted client were needed during evaluation.

## What was tested

An independent task author set the [dashboard problem](public/task.md) after the baseline was frozen. An independent implementer used only the public material and frozen CLI. The [protocol](plan.md) allocated ten minutes. The submission was sealed in about two. Both sessions ran on the same filesystem and were instructed to respect the information boundary. The [task and oracle](task.sha256) and [submission](submission.sha256) were hashed separately. The evaluator rechecked the [baseline](before.json) after scoring and before archiving this directory.

The dashboard takes up to 64 unsigned word latencies, a target and a minimum. A zero target or empty window yields a zero cutoff and no flags. Otherwise the score requires exactly one successful `largest` call and the complete list of qualifying indices, in original order. For example, a target of two on `[17, 4, 17, 22, 8]` with minimum ten produces cutoff 17 and indices `[0, 2, 3]`. Ties can expand the result beyond the target.

The [V client](attempt/review.v.in) computes the rank from the target and live input length. It uses a single empty destination with the [shortlist contract](public/API.md). A helper scans the ranked output to its last word, taking the larger of that word and the minimum. The helper then scans the original window in order, emits every qualifying index and returns the cutoff. The [Python binder](attempt/client.py) substitutes literal words, expands input pushes and sizes the pool from the input length. It makes no selection or branch decision. Both providers received the same rendered programs. Only the dependency import changed.

## Recorded results

| First-attempt measure | Heap | Insertion |
| --- | ---: | ---: |
| Admitted and correct, including cleanup | 18/18 | 18/18 |
| Within all public limits | 18/18 | 18/18 |
| Largest pool work bound | 325,444 | 325,444 |
| Largest actual work | 11,033 | 38,112 |
| Peak live cells including overlap | 231 | 231 |
| Maximum frames | 3 | 3 |

The [per-case record](results.json) includes source hashes, declared budgets, call grants, observed outputs and totals. The [oracle](hidden/reference.py) sorts independently. The hidden cases include empty inputs, equal and repeated values, a minimum above every value, a maximum word as target and as cutoff, and three 64-element windows. The [call check](boundaries.py) confirms no calls at rank zero and exactly the requested rank and public grant on the other paths.

### Why the ceilings fit

For input length `n` and rank `r ≤ n`, the public selector grant is `77*n*n + 113*n + 7`. The helper's inferred reservation on a fresh destination is `19 + 16*r + 27*n`. Loading by doubling costs at most `4*n` steps for the pushes. The remaining pool operations fit in 30 steps, including argument reads and dispatch. This fits the extra `512*n + 1024` allowance without relying on the provider's private savings. At positive length the input capacity is below `2*n`, the shortlist takes at most `n`, and overlapping old and new index buffers take at most `3*n`. Headers and live words fit in the 32-cell margin. The two calls run sequentially. The declared three frames fit the limit of 16.

This accounting is a review of the submitted client and its inferred contracts. V checked each instantiated pool. The selector ordering and exact rank length are public functional promises. Neither a general functional proof for every possible window nor an asymptotic claim was required. The task exercised the pool and borrowed array library interface. It did not require an ownership function, a scratch scope or the new retained-growth proof.

## Additional checks after sealing

A separate [development sweep](probe.py) used a counting oracle and covered every input length from 0 through 64, plus tied, excluded, repeated and disabled selections around growth boundaries. Both providers passed [109/109 cases](probes.json), with matching preflight on all 109. These are outside the held-out denominator.

A [budget probe](boundaries.json) on the 64-element all-selected case exposed a distinction worth surfacing in the CLI. The pool reports at most 325,444 work steps. Entry needs 325,555 liquid steps because the report grant must be available before its refund. Both providers pass with that amount, 231 cells and three frames. Independently removing one step, one cell or one frame fails in both check and trace. The public ceilings of 356,423 steps, 416 cells and 16 frames cover all these demands.

## Reproduction

From the repository root after building V, run the following commands. The first two reproduce the original fixture scoring and verify the call pattern and resource boundaries. The third runs the additional sweep.

```sh
python3 -B trials/04-latency/score.py .lake/build/bin/v
python3 -B trials/04-latency/boundaries.py .lake/build/bin/v
python3 -B trials/04-latency/probe.py .lake/build/bin/v
```

The source and CLI digest in `before.json` identifies the original freeze. The archived trial and subsequent documentation were added afterward, so a fresh snapshot of the repository will differ. The scoring script checks the submitted files, fixtures and frozen library hashes. Running it with a later compiler is a development replay. The archived `kit/v` records the temporary wrapper used for the implementer. The wrapper's private dependency staging directory and binary are omitted. The replay commands use the supplied CLI directly.
