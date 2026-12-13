# How much to draw

Run `v funding FILE` on a pool that already passes `v check`. It prints the work bound and the minimum liquid steps for the chosen sequence of transfers. It performs ordinary admission and requires all handles to close. An underfunded program gets the usual failure at its first failed check. Give it a generous draw and host budget first if you need to discover the minimum.

## One opening draw

On the [64-item latency review](../trials/04-latency/REPORT.md), both selector providers give the same result.

```text
pool work<=325444 minimum-initial=325555 limiting-transfer=75 gate=2773
```

Set both `pool steps` and the opening `draw` to 325555. With 231 cells and three frames the pool passes. Reducing both numbers by one leaves 2772 guaranteed steps when the report needs 2773. The eventual refund comes too late to pay for entry. The 111-step difference between funding and work is still liquid at the end, even before crediting the provider's private savings.

`limiting-transfer` counts from one in `v trace`, including the opening draw, nested commands and separate result deliveries. The report call is transfer 75 inside top-level operation 72. The first gate reaching the maximum wins ties. A zero minimum has no limiting gate.

## Scheduled funding

```sh
.lake/build/bin/v funding examples/library/shortlist.v
```

```text
pool work<=3408 minimum-first-draw=1712 later-draws=1696 releases=0 minimum-host=3408 limiting-transfer=12 gate=1692
```

- `minimum-first-draw` varies only the draw at transfer one. Keep every later draw and release in place. If the pool starts with a zero draw or a different command, the opening amount is zero and all subsequent draws stay fixed.
- `later-draws` and `releases` give totals for those fixed transfers. Moving them can change the minimum.
- `minimum-host` is the smallest `pool steps` supporting **all draws as written**, including the original opening amount. Rerun after changing it. Each release replenishes the host only for subsequent draws.

For example, `draw 9; burn 2; release 5; draw 8; burn 8;` requires 12 host steps. The first draw can fall to seven because the release needs five after the first burn. Writing `draw 7;` instead lowers the host requirement to ten. The second draw cannot rescue an opening draw of six.

## What Lean checks

[Admission](../V/Pool.lean) maintains two [credit summaries](../V/Funding.lean) using [`Credit.seq`](../V/Credit.lean). The liquid summary treats the opening draw as its input. Each subsequent transfer takes its full gate and returns only its guaranteed refund. Private job fuel, queue potential and owner cleanup credits become liquid only as their transfers return them. Burns and releases cost liquid steps even when they do no work. The host summary takes each draw and returns each release.

`Demand.replay_iff` proves necessity, sufficiency and final balance for any fixed sequence of credit transfers. `Demand.limiting` proves that at one below a positive minimum the preceding transfers pass and the reported gate lacks exactly one credit. `Funding.Valid.push` preserves the two balances as the checker admits each transfer. `Pool.funding_sound` relates a successful report to an admitted, closed plan. The histories occur only in proofs. The checker keeps a fixed number of counters and no audit events for this command.

The minimum concerns these ordered transfer gates. Changing a branch, input, provider, capacity or funding schedule can change the plan. There is no general theorem about rerunning the source with edited budgets or preserving demand under every provider substitution. [Executable checks](../tests/funding.py) replay the latency boundary and shortlist retry with both providers, and probe private credits, cancellation, burns and releases.

```sh
python3 -B tests/funding.py
```
