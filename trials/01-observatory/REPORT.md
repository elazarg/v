# V2 pilot 1 · Observatory sign-ups

The [first client](author/client.v2) passed **105 of 105 checks** with
the [budget predicted before execution](author/Prediction.md). Both
intended providers delivered all four arrays on 23 inputs, at every
storage allowance from 1,536 cells up. The faulty provider fit the same
resource contract and gave three misses instead of one on the public input.

## Work the public case

Initially slots 0, 2, 4 and 31 are free. Advance requests pick slots
0 and 2. The third wants slot 3, still closed. The remaining mask is
2,147,483,664. Open slots 1 and 3. Walk-ins pick 1, 4 and 3, leaving
slot 31. Thus the awards are `[1,4,0,2,16,8]` and the report is
`[2147483664,2147483648,1]`. The client also drops both input lists
unchanged and consumes every owner.

The author allowed **3,072 steps, 1,536 cells and one frame**. The
portable checker gives 1,984 steps, 57 cells and one frame on the public
input. Conservative rounding was allowed. Zero frames failed. So did
changing just the predicted miss count. See the [first output](score/first.txt)
and [scorer's assessment](score/Assessment.md).

## How the task was run

Three fresh Codex agents from the same model family worked in separate
contexts. The coordinator froze the checker and public guides first.

1. The [designer](design/Design.md) used the public guide and checker
   to create [two providers](design/a.vlib) with [different algorithms](design/b.vlib),
   a [faulty control](design/faulty.vlib) and the [interface](design/Interface.md).
   These were hashed before the two-wave [client task](design/Brief.md).
2. The scorer saw those materials and froze the [criteria](score/Criteria.md),
   [fixtures](score/cases.json) and [independent set-based oracle](score/replay.py)
   before the author began.
3. The author had the brief, interface and frozen public guides only.
   The author submitted both files and [hashes](author/FIRST.sha256)
   without running code or receiving feedback. The scorer then ran the
   unchanged files once and reviewed the source and arithmetic. No retries.

This is a same-model pilot with local hashes. There was no external
timestamp or isolation of file permissions. Fixtures cover every pair
of list lengths through three and sample the 32-bit masks. The sweep
covers all larger pool sizes per fixture. Neither the trial nor the
[portable theorem](../../docs/Verification.md) establishes data correctness
for arbitrary inputs or arbitrary replacements.

## Replay

From this directory after building V, run

```sh
sha256sum -c design/TASK.sha256
python3 -B score/replay.py ../../.lake/build/bin/v
```

The scorer also checks the frozen provider, scorer and submission hashes.
A run with today's checker tests compatibility. The historical binary and
guide hashes are in [FREEZE.sha256](FREEZE.sha256). The source and guides
were preserved at revision `0b87f05` under `greenfield/`. The original
run used that snapshot before the project review fixes.
