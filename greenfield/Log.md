# Checking a sample log through a provider change

Run from `greenfield/` after `lake build`.

```sh
v2=.lake/build/bin/v2
log=examples/log
"$v2" check "$log/client.v2"
"$v2" trace "$log/client.v2" 41 7 2
"$v2" relink "$log/client.v2" "$log/buffered.vlib" "$log/direct.vlib"
```

The client asks for four copies of reading 52 after the previous reading
41. It imports [submit.vlib](examples/log/submit.vlib), which calls
`appendSamples`. The buffered implementation holds the reading in one
extra cell during reservation. The direct implementation fills from
the parameter. The submitter handles both providers with the same code.

On a successful reservation the submitter retires the scratch entry.
On refusal it tries a single copy and leaves the scratch entry for
reconciliation. An unsuccessful retry leaves both arrays intact.

| Provider | Both refused | One copy | Four copies |
| --- | --- | --- | --- |
| Buffered | 5–6 cells, 38 steps | 7–9 cells, 41 steps | 10+ cells, 34 steps |
| Direct | 4–5 cells, 32 steps | 6–8 cells, 35 steps | 9+ cells, 31 steps |

These prices include setup, expression evaluation, procedure calls and
cleanup in the named source language. Four cells hold the two initial
arrays. Growing the log needs a new backing array of two or five cells
before the previous one can be released. Staging the sample adds one
cell to each threshold.

The full client promises `delivers ([41,52,52,52,52], [])` at 34 steps,
two frames and **every size from ten cells upward**. Explicitly tracing
seven cells explores a scenario outside that promise. The following
smaller guarantee requires only the prefix of the first drop.

```sh
"$v2" verify "$log/client.v2" 41 7 2 41,52
```

## A replacement that fails only in a larger pool

[compact.v2](examples/log/compact.v2) archives one representative reading.
It trims three extra copies after a complete write, or retires the scratch
entry itself after a retry. Its exact drop history must be `[[41,52],[]]`
with 50 steps, two frames and at least seven cells.

```sh
"$v2" verify "$log/compact.v2"
"$v2" relink "$log/compact.v2" "$log/buffered.vlib" "$log/direct.vlib"
"$v2" check "$log/wrong-word.vlib" --against "$log/buffered.vlib"
"$v2" relink "$log/compact.v2" "$log/buffered.vlib" "$log/wrong-word.vlib"
```

The final command should fail. The candidate multiplies the reading by
the requested count. A singleton retry writes 52 correctly at seven and
eight cells. At nine cells the larger reservation succeeds, so the log
contains 208. Checking the minimum size alone would miss this error.

```text
relinked client: at 9 cells, expected drops=[[41,52],[]], observed drops=[[41,208],[]]
```

The other negative control, `always-full.vlib`, pays for a refusal on
every call. It passes the same procedure comparison and fails the compact
client at seven cells. Both controls illustrate the separate questions
answered by `--against` and `relink`. The first checks the provider's
interface. The second also rechecks the unchanged client's promises with
the new provider in its import graph.

## Ingest after a refusal

[ingest.v2](examples/ingest.v2) keeps packet ID 42 pending until reading 31
enters the log. After the first attempt it releases a two-cell decoder and
retries if needed. A final zero heartbeat requires no additional write.
The delivery list includes the decoder, the pending IDs and the log in
their actual drop order.

```sh
"$v2" trace examples/ingest.v2
"$v2" verify examples/ingest.v2
python3 -B tests/log.py
```

| Cells | Required steps | Attempts | Final pending IDs | Log |
| --- | --- | --- | --- | --- |
| 7–8 | 49 | Both refused | `[42]` | `[11,23]` |
| 9–10 | 56 | Retry succeeds | `[]` | `[11,23,31]` |
| 11+ | 46 | First succeeds | `[]` | `[11,23,31]` |

A 50-step budget admits the eight-cell case, fails at nine and ten,
then succeeds at eleven. At eight cells the reading is still pending.
The declared 56-step budget covers delivery starting at nine cells. The
test also moves `drop decode;` before the first call in a temporary copy.
That version verifies the same exact drops from nine cells for 46 steps.
The allocation decisions change, and both versions satisfy the stated
delivery goal. The test makes this source edit explicitly.
