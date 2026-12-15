# Trial 14 · Enrollment in two rosters

The [first client submission](client.vlib) passed **133 of 133 schedules with each provider**. All 133 pairs differed in actual work. Both builds gave exactly the same client summary. A provider that always appends zero passed the same resource checks and failed 45 schedules.

This is a project-selected exercise with an independent client author. The author had to hold a private offer while checking a second roster. A failed second reservation cancels the first, leaving its extra capacity available. Existing members count as successes even in a full pool. See the [task](task.md) and [provider contract](interface.md).

## Could the author predict the result?

Yes. Starting with `[7]` and `[9]`, a request to enroll 42 gave the [predicted contents, capacities and cleanup](prediction.md) with both providers. Each roster enters with one occupied position and no spare capacity.

| Cells | Contents at return | Capacities | A call work | B call work | A pool minimum | B pool minimum |
| ---: | --- | --- | ---: | ---: | ---: | ---: |
| 6 | `[7]`, `[9]` | 2, 1 | 44 | 48 | 52 | 56 |
| 7 | `[7, 42]`, `[9, 42]` | 2, 2 | 51 | 55 | 59 | 63 |

With six cells, the first reservation leaves only one free cell. The second needs two while its original block is still live. Cancellation returns one credit. All four executions return zero held credits.

A draw of six failed on entry to the client as predicted. The author proposed 508, using the published call cap of 500 and eight steps for setup and cleanup. V inferred `64*capacity + 99`, giving a sufficient call grant of 291 on these inputs. This covers either provider with either cell budget. The linked minimum for the whole schedule depends on which operations actually run. The exercise asked for a sufficient draw and did not measure how well the author could minimize it.

## Method and limits

Two independent Sol sessions implemented the [early forward scan](A/roster.vlib) and [full reverse scan](B/roster.vlib) under assigned strategies. They shared the representation and reservation policy. A third Sol session received the task and interface and could read public documentation. It had no prior project conversation, provider code, test inputs beyond the stated predictions or checker feedback. The interface discloses the private payload type. The client cannot open it. The author correctly distinguished behavior assumptions from proved resource bounds.

The [plan](plan.md), scorer, provider sources and [executable digest](checker.sha256) were recorded at `843ad82`. The submission and predictions were recorded at `dab10df` before checking. The first scoring attempt stopped before any schedule. The scorer expected to see function names through an export list that hides them. The [corrected scorer](score.py) checks names in an auxiliary scope importing both libraries. All behavioral runs and client summary comparisons still use the original sealed client. No input, oracle, budget or submission changed.

The scorer checks returned arrays and capacities, admission, charges and final settlement. The client source was also inspected for ordering and use of contracts. The faulty control shows why the meaning of a successful enrollment still needs testing. The two providers differ in search cost, share their allocation strategy and exercise the same ownership layout. This result leaves unrelated provider designs and human usability open.

## Replay

After `lake build`, run from the repository root. The probe uses a temporary copy so the same client can import either provider.

```sh
v=.lake/build/bin/v
trial=trials/14-enrollment
python3 -B "$trial/score.py" "$v"
dir=$(mktemp -d)
cp "$trial/client.vlib" "$trial/probe.v" "$dir/"
for provider in A B; do
  cp "$trial/$provider/roster.vlib" "$dir/roster.vlib"
  "$v" explore "$dir/probe.v" --cells 6,7
  "$v" funding "$dir/probe.v" --cells 6
  "$v" funding "$dir/probe.v" --cells 7
done
```
