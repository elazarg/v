# Trial 08 · Audited device reports

**The first submission passed all 18 cases with each provider.** The [client](attempt/client.vlib) records a reception in the audit, then attempts the history append while the returned audit stays live. On history refusal, it reuses that audit for a loss entry. It composes up to three contract calls in nested focus and match blocks over two owners in one pool. The successful reception remains committed if either later operation refuses. [Task](public/task.md) · [Public contract](public/terms.md)

## Holdout

The evaluator froze revision `ed91e08`, the interface, two providers and wrapper before the independent author received the interface. The author chose the device report workflow and sealed the task, Python oracle and 18 fixed cases. A separate fresh Sol implementer received the public materials and a ten-minute allowance. The kit used four frozen documentation files with examples of the specific provider removed from two of them. The wrapper used the direct provider and filtered its check output. The implementer reported relying only on the public materials. Sessions shared a filesystem and followed explicit access instructions. [Plan](plan.md) · [Baseline](before.json) · [Protocol seal](protocol.sha256) · [Kit seal](kit.sha256) · [Task seal](hidden/task.sha256)

The evaluator verified and ran the unchanged submission against both providers before further development. The scorer checked pool admission, initial occupancy, array contents and capacities, the temporary cell peak and ledger cleanup. Source inspection confirmed the call ordering and ownership use. The runtime traces expose the final arrays and the aggregate work charge. The charge difference checks the expected call count indirectly. [Scorer](score.py) · [Scorer seal](scorer.sha256) · [Submission seal](submission.sha256)

## Results

| Observation | Direct | Copy |
| --- | ---: | ---: |
| Accepted and correct returned contents and capacities | 18/18 | 18/18 |
| Setup and ledger checks, including cell peak and cleanup | 18/18 | 18/18 |
| Concrete call grant range | 10–31 | 12–37 |
| Actual work range | 9–31 | 11–37 |

Both providers produced the same pair of arrays and the same temporary cell peak in every case. With five cells, history `[7]` at capacity 1, and report `(8, 41, 42)`, both later operations refuse and audit retains `[41]` at capacity 1. With six cells, history grows to `[7, 8]` at capacity 2 and the audit is the same. The fixtures cover all four exit paths, heartbeats, and growth or refusal under competition for space. [Oracle](hidden/oracle.py) · [Cases](hidden/cases.json) · [Results](results.json) · [Results seal](results.sha256)

With either provider the checker reports a grant ceiling of `7*capacity + 51`, up to `8*capacity + 4` extra cells, and three frames. Concrete call grants and charges vary by path. The providers differ by a single local copy of the sample. Its initialization makes the copy provider spend two additional steps per invocation, including heartbeats and refusals. Each case had the expected difference of two, four, or six steps. The providers share a reservation and control strategy, so the experiment tests one modest implementation change over a finite set of layouts. Functional equivalence across providers in general requires separate evidence. The experiment uses generous step funding and leaves tighter resource bounds unevaluated. [Direct provider](tool/direct.vlib) · [Copy provider](tool/copy.vlib) · [Results](results.json)

The first library check passed and listed `uses contract tryReading`. The only reported diagnostic came from an optional smoke example that started a pool program with `use`. In a pool program, put `use "client.vlib";` inside the `pool { ... }` block. In a library file, the submitted top-level `use "reading.vlib";` is valid. The scorer used the pool syntax and verified both public example layouts. [Implementer notes](attempt/notes.md) · [Scorer](score.py)

## Reconstruction and replay

Run from the repository root. The [reconstruction script](reconstruct_kit.py) reads the four documents from the frozen Git revision, removes the recorded passages from `Interactions.md` and `Ownership.md`, checks all document digests and installs the archived wrapper. Supplying `--cli` also verifies the original executable's digest and installs it with the direct provider in the wrapper's expected layout.

```sh
trial=trials/08-reports
scratch=$(mktemp -d)
python3 -B "$trial/reconstruct_kit.py" "$scratch"
(cd "$scratch" && sha256sum -c "$OLDPWD/$trial/kit.sha256")
(cd "$trial" && sha256sum -c protocol.sha256 hidden/task.sha256 scorer.sha256 submission.sha256 results.sha256)
cp "$trial/hidden/oracle.py" "$scratch/"
python3 -B "$scratch/oracle.py"
cmp "$trial/hidden/cases.json" "$scratch/cases.json"
```

The original executable's digest is in [before.json](before.json). Use an original executable if available. To build the frozen sources in a separate directory, extract the revision with `git archive` and run `lake build v` there using its pinned Lean toolchain. A rebuild can differ in binary digest. The scorer also accepts that binary so its output can be compared with the historical evidence.

```sh
frozen_source=$(mktemp -d)
git archive ed91e08 | tar -x -C "$frozen_source"
(cd "$frozen_source" && lake build v)
python3 -B "$trial/score.py" "$frozen_source/.lake/build/bin/v" > "$scratch/results.json"
diff -u "$trial/results.json" "$scratch/results.json"
```

Archive verification matched all 573 baseline inputs against the frozen Git revision. The reconstructed documentation, regenerated cases and replay with the original executable matched the recorded files byte for byte.
