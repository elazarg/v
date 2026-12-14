# Trial 09 · Stock transfers

**Both submissions scored 100/100 on frozen V.** Each passed 25 hidden cases with ample resources and again with no free cells, four frames and exactly the specified step allowance available at each call. Each also passed all 92 nonempty prefix checks. The compiler checked the resource ceilings for all inputs. The reference program checked behavior on the sampled inputs.

The [task](public/task.md) asks a library to own two warehouse buffers as one opaque pair. Move a quantity at a specified index in either direction. Reject a missing index before checking the sender's balance, then check for overflow at the receiver. Preserve both buffers on refusal. A caller can keep using the pair after any outcome and ultimately recover both buffers in their original order, with their individual lengths and capacities preserved.

## Independence and scoring

V, the executable and the public documents were [frozen](before.json) at [5b73e4a](https://github.com/elazarg/v/tree/5b73e4adf60284a6ba72ea950b8dd704f3cdde84) before task selection. A fresh Sol session selected the problem and sealed the public specification, rubric, [reference implementation](hidden/oracle.py) and [cases](hidden/cases.json) before disclosure. Two other fresh Sol sessions each received the same documentation, task and executable in separate directories. Neither had project history. All sessions shared one machine and followed explicit access instructions. The directories provided no security isolation.

The [plan](plan.md) allowed 12 minutes per attempt. Both authors finished in about 2½ minutes, including their own tests. They could iterate before submitting once. Both submissions count. The main session wrote the [scorer](score.py) and [supplementary audit](audit.py) before inspecting the submissions, recorded the first results outside the repository, and verified the original baseline again before making any repository changes. No compiler changes were needed. Python generated clients and evaluated results. All stock operations ran in V.

| Frozen evidence per submission | [A](attempt/A/stock.vlib) | [B](attempt/B/stock.vlib) |
| --- | ---: | ---: |
| Interface | 10/10 | 10/10 |
| Behavior, including cleanup | 60/60 | 60/60 |
| Resource clauses and budget runs | 30/30 | 30/30 |
| Ordinary / exact funding / open then close | 25 / 25 / 25 | 25 / 25 / 25 |
| Prefix checks, outside score | 92/92 | 92/92 |
| One-step deficits rejected, outside score | 4/4 | 4/4 |

There were 21 single-pair cases and four interleaved schedules, with up to three pairs live. The tests covered empty buffers with capacity, unequal lengths, a late index in 73 words, simultaneous reasons for refusal, zero transfers, and unsigned arguments up to 4,294,967,295. The [pool clients](scoring.md) used public matches to save each exit in a preallocated marker. They checked every marker and both returned arrays per pair, balanced credits at every trace entry and checked final cleanup. The largest fully occupied pool held 156 cells including client storage.

The [prefix audit](prefixes.json) closes all pairs after each nonempty prefix and compares them with the reference. It includes the 24 full schedules containing moves, so 68 observations were additional. This catches an intermediate wrong state even when a later move would mask it. The audit also tried one call per exit with one credit less than the concrete need in its trace. V rejected all eight before execution.

## What the operations cost

Both libraries published grants of 16 for open and close and 256 for a move. Every operation published zero extra cells and at most four frames. The [checked summaries and traces](results.json) give tighter numbers. Open and close each needed and spent two steps and had a one-frame bound. Both move bounds use two frames. These are abstract V steps and checked frame bounds.

| Move exit | Occurrences per library | A inferred grant | A spent | B inferred grant | B spent |
| --- | ---: | ---: | ---: | ---: | ---: |
| Moved | 55 | 108 | 106–108 | 102 | 100–102 |
| Missing | 20 | 36 | 29–34 | 38 | 32–36 |
| Insufficient | 10 | 56 | 54–56 | 54 | 52–54 |
| Overflow | 7 | 78 | 76–78 | 72 | 70–72 |

The step allowance was available to the caller at entry. Each direct call took only its concrete need and spent it all. Even a missing index cost at least 29 steps. No transfer kept credits or allocated storage.

Both implementations reorder the owners into sender and receiver order, lend one buffer at a time, check both indices and both balances before writing, then restore the original order. Each uses five array helpers with inferred work. The write helpers recheck the index because the earlier checked index is local to its loan. A branches on each presence result separately. B combines them with `min` and factors out restoration and wrapping. B has a cheaper worst case and a slightly higher bound for missing items.

Both authors initially put a pool import at file scope. B also tried `array fn` for an array helper. See the original [A notes](attempt/A/notes.md) and [B notes](attempt/B/notes.md). Both recovered using the supplied kit. The [README](../../README.md#reuse-an-array-library) now shows a complete pool import.

## Follow-up after scoring

A [second client](client.vlib) opens, moves, records the exit and closes on every invocation. It uses `call contract` for all three library calls. The [replay](modular.py) passed all 24 nonempty schedules with each unchanged provider, keeping only arrays between invocations. Both checks gave the same 298-step grant, zero extra cells and five frames. The grant includes 288 steps from the three public ceilings and ten client steps. Across the 92 invocations A spent 43–122 steps and B spent 46–116.

The follow-up summary now identifies the linked source of progress at all three calls. These providers publish receipt ceilings without a free-cell allowance. The data, costs and original trial scores are unchanged. The [replacement check](../../docs/Modularity.md#checking-a-replacement) requires an explicit allowance to certify progress independently.

A [negative control](modular.json) changes A's subtraction to `count - 0` in a temporary copy. Ask to move one unit from 11 to 0.

| Provider | Exit | Sender | Receiver | Client spent | Client grant |
| --- | --- | ---: | ---: | ---: | ---: |
| Original A | Moved | 10 | 1 | 120 | 298 |
| Faulty copy | Moved | 11 | 1 | 120 | 298 |

Both satisfy the published resource clauses. The reference detects the extra unit. A functional guarantee here would have to relate values on two owners across an update. No stock conservation claim occurs in the contracts.

The two authors converged on almost the same design. This is evidence for using fixed-size loans, products and opaque ownership together. The trial had generous step ceilings, required no storage growth, and did not exercise named measures, suspension or substantially different representations. It gives no estimate of human usability.

## Replay from the repository root

After `lake build`, run `bash tests/replay.sh` for all trials, or run just this one.

```sh
set -eu
t=trials/09-stock
scratch=$(mktemp -d)
(
  cd "$t"
  sha256sum -c protocol.sha256 hidden/task.sha256 scorer.sha256 submission.sha256 audit.sha256 results.sha256
  python3 -B hidden/oracle.py | cmp - hidden/cases.json
)
v=.lake/build/bin/v
python3 -B "$t/score.py" "$v" >"$scratch/results.json"
python3 -B "$t/audit.py" "$v" >"$scratch/prefixes.json"
python3 -B "$t/modular.py" "$v" >"$scratch/modular.json"
for file in results prefixes modular; do
  diff -u "$t/$file.json" "$scratch/$file.json"
done
```

To reconstruct the public reading material and assignment from Git, run `python3 -B trials/09-stock/reconstruct_kit.py "$scratch/kit"`. Add `--cli .lake/build/bin/v` to include the executable if it matches the frozen digest. The archive records its digest and source revision. It omits the binary. A later development replay uses the current build.
