# Trial 10 · Print queue admission

**Frozen result, 0/26 schedules admitted with A and 0/26 with B.** The checker rejected the grant declaration before any of the 99 nonempty prefixes ran. There were no observations of incorrect data or exhausted credit in that run. Both providers produced the [same diagnostic](results.json).

```text
in process: all inputs: grant: cannot prove 276*capacity + 8589934790 ≤ 300*capacity + 512 by coefficient comparison
```

## What was held out

At [83c4cfd](https://github.com/elazarg/v/commit/83c4cfd51db5ca60d0c84063cf092a487b97cb4a) the evaluator fixed a [capped append and first-zero query](public.md). Independent Sol sessions wrote [A](A/gate.vlib) and [B](B/gate.vlib). A stops at the first zero. B visits the entire result. Both passed the same [12 preliminary probes](providers.py), spending [30 and 149 steps](provider-probes.json) on one input. An independent setter chose the [client policy](task/spec.md), [reference model](task/oracle.py) and [schedules](task/hidden.json) after the public agreement was fixed. The [plan](plan.md) specifies the access restrictions. These were separate sessions on one machine with instructions, without OS isolation.

The author saw the public agreement, task, [entry point](kit/interface.md), frozen docs and a [wrapper](kit/v) exposing provider A. The evaluator sealed the [scorer](score.py) and [funding audit](audit.py) before reading the submission. The scorer checks each prefix from a fresh pool. It observes exits using separate preallocated markers, compares all three arrays and capacities, checks each call's receipt and balances the pool through cleanup. Seventeen schedules start with zero free cells.

## What failed

The [submission](attempt/client.vlib) uses only the public operation. It observes backlog length, calls `stage` once before any edits and uses its returned word only on success. It removes a prefix from incoming and sometimes a second prefix from backlog. Each removal shifts surviving data and trims the suffix. The helper caps the trim width at initialized length. Its caller receives a price depending on the width, then loses that bound when a local word goes out of scope. Twice the maximum word accounts for 8,589,934,590 of the constant term.

The [author's notes](attempt/notes.md) record a separate experiment raising the grant and a second limitation. The shift uses a word as an index into the reversed array. It assumes initialized lengths fit a word. The task gives no such restriction. Even proving the requested resource bound would leave this data limitation.

## Reproducing the frozen score

The [snapshot](before.json) records the original inputs and executable digest. The evaluator verified it again after scoring. From this directory, pass a binary built at the frozen revision to the following commands. A rebuild can have a different binary digest.

```sh
sha256sum -c protocol.sha256 scorer.sha256 submission.sha256 results.sha256
(cd task && sha256sum -c SHA256SUMS)
V_DIAGNOSTICS=short python3 -B score.py /path/to/frozen/v | diff -u results.json -
```

To reconstruct the [author kit](kit.sha256), put the frozen revision’s `docs/` and copies of this trial’s `public.md` and `task/spec.md` alongside `kit/v` and `kit/interface.md`, create an empty `kit/work/` and place the frozen binary at `./v`. Check the files with `(cd kit && sha256sum -c ../kit.sha256)`.

## Development replay of the unchanged client

V now proves two possible upper bounds for each successful suffix removal. It can charge for the requested width or use the fact that every pop consumes an initialized word in the current allocation. Short trims always cost two. The compiler tries the width proof first and checks a capacity proof through linked helpers if needed. Every helper still has to meet its own proof clauses. A contract call sees only its declared price.

With the original source and ceilings, [both providers](development/unchanged.json) passed **26/26 schedules and 99/99 prefixes each**, including all six exits. The inferred grant was `280*capacity + 200`, extra peak was at most `capacity`, depth was four frames and the zero-free-cell progress claim verified. The [funding audit](development/funding.json) ran each complete schedule at its minimum guaranteed opening credit and checked rejection one credit below.

| Across the 99 calls in complete schedules | A | B |
| --- | ---: | ---: |
| Sum of grants | 44,331 | 44,331 |
| Actual work inside process | 24,152 | 29,365 |
| Returned credits | 20,179 | 14,966 |

Each call contributes once here. Setup, observation, cleanup and the repeated shorter prefixes are excluded. The original length limitation remains. Run `bash tests/replay.sh` from the repository root to compare the development results and verify the frozen hashes.

## Development replay with direct prefix removal

The [second client](development/client.vlib) replaces the shift, reverse and fetch helpers with one owning function. It publishes a capacity bound and progress with zero free cells. All three sites invoke it through `call contract`.

```v
own fn printRemovePrefix(array, word width) returns array
prove {
  grant <= 2*capacity + 4, extra_cells <= 0, frames <= 1;
  progress with 0 free_cells;
} {
  trim width from front;
  match { ok {} short {} }
}
```

A short request leaves the input intact. In this application the written data agreement ensures that a staged count fits the incoming array and a positive position fits the backlog. The [trim proof](../../V/LinearTrim.lean) works at arbitrary natural lengths. The transfer count uses two lengths saturated at the maximum word. This difference is exact because a positive append requires both lengths to fit the word-sized limit. The provider still reports a position modulo `2^32`, as specified.

The [replay](development/compact.json) passed all 26 schedules, 99 prefixes and 26 opening-credit boundaries per provider. The inferred grant fell to `84*capacity + 108`, with unchanged extra peak and depth bounds. Total grants across the 99 calls fell to 26,754. A spent 8,979 steps and B spent 14,192. This includes the benefit of removing the two reversals and slot traffic.

The [control](development.py) changes A to return zero even when it finds a delimiter, preserving its array edits. Both the standalone replacement check and the client's resource proof pass. **Only 4/26 schedules and 16/99 prefixes match the reference.** The prover covers public receipts. The independent data oracle still matters.

The shorter implementation retains another awkward dependency. Subtraction and two comparisons each borrow the permits array to run a fixed helper that never reads it. The next replay removes that dependency.

## Development replay with scalar expressions

The [scalar client](development/scalar.vlib) removes three array helpers. It computes `word appended = after - before;` in the current frame, tests `if position == 1` for a heartbeat and checks `if position - 2 > payload_limit` for an oversized job. It reaches the subtraction only after excluding positions zero and one. The two remaining array helpers read the queue ID and spend the first matching permit.

The [comparison](scalar.py) checks both providers against the same oracle and the previous replay. All 26 schedules, 99 prefixes and 26 opening-credit boundaries passed for each provider. [Results](development/scalar.json) include the full schedules once each in the following totals.

| Metric | With helper loans | Direct expressions |
| --- | ---: | ---: |
| Inferred process grant | `84*capacity + 108` | `84*capacity + 92` |
| Sum of grants per provider | 26,754 | 25,696 |
| Process work with A | 8,979 | 7,921 |
| Process work with B | 14,192 | 13,134 |
| Sum of minimum opening credits per provider | 25,991 | 24,933 |

No call used more work or a larger grant. Per-call free space and extra cells, schedule peaks and frame bounds stayed the same. The submission and earlier replays remain separate evidence.
