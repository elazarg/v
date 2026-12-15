# How much should the sample log draw?

The [client](../library/sample-log-pair.v) starts with `log = [41]` and
`scratch = [9]`. It asks for four copies of 52. On success it trims the scratch
item. On refusal it retries once with a single copy and keeps the scratch item.
It drops both arrays on every path.

An [AI author](../../docs/Evaluation.md#writing-a-client-from-the-public-contract)
wrote the client from a public contract. This AI-written walkthrough and
[replay](../../tests/sample_log_demo.py) revisit that known example. Read the
predictions first, then check them from the repository root.

```sh
lake build
python3 -B tests/sample_log_demo.py
```

## Predict a sufficient budget from the interface

Run `lake exe v check examples/library/sample-log-pair.v`. Read the lines for
`submitSamples`, the wrapper that uses `call contract appendSamples`.

* Creating each array costs one step and pushing its first word costs two.
  Setup spends six steps and leaves four cells live, two headers and two words.
* The [pair's capacity index](../../docs/Ownership.md#paired-owners) is
  `4 - 1 = 3`. The wrapper's grant is bounded by `3 + 26 = 29`. For progress
  it suffices to leave `2 × 3 + 8 = 14` cells free and provide two frames.
* Each drop costs one step. Budget **37 steps** (`6 + 29 + 2`), **18 cells**
  (`4 + 14`) and **two frames** for the whole client.

These numbers cover a completed call and cleanup. The wrapper can finish even
if `appendSamples` returns `Full` twice. To predict which words survive, inspect
the two implementations.

Lean [derives the grant once](../../docs/Verification.md#check-a-client-with-a-retry)
for the direct provider. Both calls use the same public contract, so the proof
transfers that allowance and the two drops to the buffered link. It starts at a
valid binding. The replay also tests the six setup
steps and the data in both arrays. The nine-cell run below explores what can
happen with less space than the proof requests.

## Predict the data from each provider

The [direct provider](../library/sample-log.vlib) reserves room for four
new words. During growth it needs five fresh cells for the new backing array
while the old one is live. The [buffered provider](../library/sample-log-buffered.vlib)
saves the sample in one extra cell across each request.

At 18 cells both can grow. At nine cells only five are free. Direct can still
grow. Buffered has just four free after saving the sample. It returns `Full`
and releases the saved cell. The retry needs only two fresh cells plus the
saved cell. Peak occupancy on that path is `4 + 1 + 2 = 7`.

| Provider | Pool cells | Call steps | Peak cells | Minimum draw | Log at drop | Scratch at drop |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| Direct | 18 | 18 | 9 | 26 | `[41, 52, 52, 52, 52]` | `[]` |
| Direct | 9 | 18 | 9 | 26 | `[41, 52, 52, 52, 52]` | `[]` |
| Buffered | 18 | 22 | 10 | 30 | `[41, 52, 52, 52, 52]` | `[]` |
| Buffered | 9 | 25 | 7 | 33 | `[41, 52]` | `[9]` |

### Count the steps by hand

Each [dispatch, focus block, match and wrap](../../V/LinearChecker.lean)
costs one. On these one-word inputs, a successful growing
[reserve and fill](../../V/Owned.lean) costs two for reservation and copying,
then one plus the number of new words for filling. Refusal spends two.

* Direct spends `1 + 2 + 5 + 1 + 1 = 10` on dispatch, reserve, fill, match
  and wrap. The wrapper adds eight for its dispatch, two focus blocks,
  two matches and a [three-step trim](../../V/LinearTrim.lean).
* Buffered adds four per attempt for [save and take](../../V/LinearSaved.lean)
  plus the extra focus block. That brings first-try success to 22.
* On retry the buffered provider spends `1 + 4 + 2 + 1 + 1 = 9` on refusal
  and `1 + 4 + 2 + 2 + 1 + 1 = 11` on the smaller append. The wrapper adds
  five for dispatch, two focus blocks and two matches.

## Inspect the boundary

The replay keeps the client byte-for-byte unchanged and swaps the imported
file in a temporary directory. To inspect the buffered run directly, try
these commands. The last one should fail at `drop scratch`.

```sh
v=.lake/build/bin/v
client=examples/library/sample-log-pair.v
"$v" explore "$client" --cells 18,9 --draw 37
"$v" funding "$client" --cells 18
"$v" trace "$client" --cells 18 --draw 30
"$v" trace "$client" --cells 18 --draw 29
```

At 30 the call leaves two liquid steps. At 29 the checker predicts only
one and rejects the pool before execution. The replay checks both sides of every cutoff in
the table, including zero held credits and zero live cells after cleanup.

## Try to fool the checks

The replay changes one line at a time in a temporary buffered provider.

| Change | Resource comparison against direct | Data at 18 cells |
| --- | --- | --- |
| Raise `progress with 1 free_cells` to 2 | Rejected for weakening a public promise | Still correct |
| Replace `fill reading;` with `fill 0;` | Accepted | Wrong log `[41, 0, 0, 0, 0]` |

The [replacement check](../../docs/Modularity.md#checking-a-replacement)
and the data test catch different errors. The four runs illustrate this
client. For more cell counts see the [original sweep](../../tests/provider_example.py).
