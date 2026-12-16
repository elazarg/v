# Trial 03 · Parcel weight audit

**Partial result.** Each provider passed the two visible cases and 11 of 12 hidden cases. The [client](attempt/audit.v.template) needed no private provider information. Both providers gave identical public resource summaries and failed the same input. The language still lacks a way to pass a computed word to a pool call.

## Frozen attempt

A fresh Sol session wrote the [task](task/spec.md) from the public shortlist API without reading the repository. A different fresh Sol session implemented it in a separate directory using the [API notes](public/API.md), language documentation and frozen CLI. The implementer reported no provider inspection. Access restrictions were by instruction. The evaluator checked both providers after the submission was sealed. The [plan](plan.md) allowed ten minutes. The public task opened at 17:49:38 UTC on 2026-12-13. The [submission](sealed.sha256) was sealed at 17:58:22.

The [toolchain and library manifest](before.json) was recorded before task selection and verified again after scoring. An early copy of the generated [fixtures](task/initial-copy.json) was taken while the task author was finishing the reference. The author changed one tolerance from 10 to 6 and the corresponding excess from 5 to 9. The public specification and reference program hashes were unchanged. The [final task manifest](baseline.sha256) was recorded at 17:50:04, after the public specification opened and before the submission was sealed. Both copies stayed hidden from the implementer. The independently regenerated fixtures matched the final copy byte for byte. Both versions of that case passed with both providers.

## What broke

For `n` parcels the client needs `p = min(k, floor(n/2))` lightest and heaviest weights. [A nested call](attempt/counterexample.v) failed with `in audit_attempt: a stream accepts input loops and emits followed by an optional return`. A pool accepts literal word arguments. It cannot forward the result of a word calculation to another call. The [strict binder](attempt/client.py) passes the original request `k`. The V scan clamps the number of pairs it processes, too late to change either allocation.

For `[50, 9, 50, 6, 30]`, a maximum word count and four free result cells, the two outputs should each hold two words. Their paired widths are 44 and 41. At tolerance 15 the expected report is `[2, 55]`. The first selector requested five cells, refused, and left the original `[7, 33]`. A [two-word counterexample](attempt/failing_fixture.json) also exposes premature refusal on the second call. Even with abundant space the strict approach can exceed the exact two-result limit of `2*p` words.

The [comparison binder](attempt/derived_count.py) supplies `p` from Python. It passed all 14 cases for each provider. This isolates the missing argument flow. It violates the requirement to compute the count inside V and earns no credit toward the frozen score. The [implementer's own checks](attempt/notes.md) matched 68 of 86 cases with literal counts and 86 of 86 with host-computed counts. Those cases were separate from the held-out set.

## What transferred

| Observation across the 14 fixtures | Heap | Insertion |
| --- | ---: | ---: |
| Strict programs admitted | 14 | 14 |
| Strict status, report and selector sequence correct | 13 | 13 |
| Original input preserved | 14 | 14 |
| Largest checked work bound | 272,867 | 272,867 |
| Largest observed work | 12,431 | 20,947 |
| Peak cells including fixture and report | 74 | 74 |
| Peak frames | 3 | 3 |

[Scoring](score.py) used the same rendered source for both providers. Only the provider import changed. It checked every call's charge and refund, peak storage, rejection at one fewer frame, final input and report, and the number, order and limits of selector calls. Measured work includes fixture construction and cleanup. The [results](results.json) keep the measured charges separate from preflight bounds. Status is reconstructed from the selector events in the trace. The client cannot return a reusable tagged result from this pool.

The two-cursor predicate alternates between the lists. Three scans first compute the report and then deliver its fields one at a time. Each scan takes linear work in `r = min(k,n)`. For positive `p`, `r <= 2*p+1`. Probe calls either exit early, see an empty reader, or refuse before traversing it. Actual work outside the selectors is thus `O(p+1)` after fixture setup, even though a probe can require a linear grant in `n`. The binder supplies length metadata, including bit length, and accounts separately for three constant handle cells. It clips excess free capacity above the two selectors' maximum demand.

The client deliberately requests an allocation that cannot fit to enter an `else` block. Swapping an empty handle with the original input on refusal suppresses later work. A final swap restores the input. This works with the published allocation rule but makes control flow depend on the pool header. Explicit success and refusal continuations and an atomic report update would eliminate that dependency and the repeated scans.

## Reproduce

After `lake build`, run the following from the repository root. The first score is immutable. Later compiler runs are development comparisons.

```sh
(cd trials/03-parcel-audit && sha256sum -c baseline.sha256 sealed.sha256 first-result.sha256)
python3 -B trials/03-parcel-audit/score.py .lake/build/bin/v > /tmp/parcel-score.json
diff -u trials/03-parcel-audit/results.json /tmp/parcel-score.json
```

## Redaction after scoring

On 2026-12-16 the public archive was resealed. Line 9 of [the implementer’s local verification script](attempt/verify.py) contained an absolute home directory. The script now locates the checker relative to the checkout. This is the only change inside the submitted directory. It changes how that optional script locates its executable. The official scorer takes an explicit executable argument and never imports this script.

The submission seal changed only at the row for that script. The outer seal changed only at the row for the submission seal. The task, scorer, client, fixtures, result bytes and original timestamps are unchanged. The earlier digests below identify the original archive. The new seals describe the redacted copy.

| File | Original SHA-256 | Redacted SHA-256 |
| --- | --- | --- |
| `attempt/verify.py` | `9a56465358c25cf684ddf9a1c39365e44f5c13c8b092a06f0412de0e3f997a59` | `6c76d07cfa6dc51185093e37cf9b67e0975fa815f825d34fee8fc8ff267ed711` |
| `sealed.sha256` | `352f3f752e33454e9f7e70ac3b6da970d0ddda23b700bf93c537f241091297b0` | `9a413e49413bd14c84116c2232c2d2112e0d44f74ef3edd030a006c025e9cba3` |
| `first-result.sha256` | `42a61d22945496814d51795d11084588e67a63e97d2b49380d785c2a4d867a75` | `ea6994cd99219dbe42c5fdbc948eacf71661f17358116559995c5f1eb1081884` |
