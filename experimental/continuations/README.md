# Can the caller rely on the same reservation tomorrow?

The original experiment uses the [ticket library](../../examples/library/tickets.vlib). These exploratory files remain independent of normal builds and tests. Run from the V root after `lake build`.

```sh
lake env lean experimental/continuations/Room.lean
python3 -B experimental/continuations/replay.py
```

## A stronger test than equal totals

In [settlement](../../docs/Ownership.md#settlement-and-the-next-request) a caller can distinguish two layouts by immediately retrying A. Suppose we also record, for each owner, **every reservation size that would succeed now**. Can an unrelated allocation invalidate that description?

Start with A = [9] and B = [2] in a nine-cell pool. Reserve one additional word on just one of them and abort. Both runs reach the same balances of 83 free credits, zero held and five cells occupied, including two array headers. Both owners in both runs can take any single request from zero through three words. That statement concerns readiness alone. A caller observing capacity, grant or resize cost can already distinguish the layouts.

| Prepared owner | Capacities A, B | Largest request on A now | With an empty scratch array live | After dropping scratch |
| --- | --- | ---: | ---: | ---: |
| B | 1, 2 | 3 | 2 | 3 |
| A | 2, 1 | 3 | 1 | 3 |

Each column starts from a fresh copy of the prepared state. An empty scratch array consumes one header, leaving three free cells. Ask A for two more words. Neither layout can fit them in place. The [allocator](../../V/Owned.lean) needs a replacement of size `max(length + count, 2 * capacity)` while the old storage stays live. A with capacity one needs three cells and succeeds. A with capacity two needs four and is refused. Dropping scratch before the request restores success in both runs, even though allocation and release spent credits.

[The replay](replay.py) checks and traces 30 V programs, covering requests zero through four in all six settings. Success commits copies of 8 to A. Refusal leaves A unchanged. [The Lean file](Room.lean) checks initial agreement for **all** natural counts and the separating request after one cell is taken. The general result for an unchanged owner and a funded primitive now lives in [`Owned.reserve_at_any_space_iff`](../../V/OwnerObservations.lean).

> A request succeeds with every possible free-space allowance exactly when it fits in the owner's spare capacity.

**Decision for V.** Keep the existing distinction. [Linear.available](../../V/LinearPath.lean) already takes the storage allowance as an argument. A proof of readiness at one allowance cannot be reused blindly after the allowance shrinks. An in-place spare guarantee can survive unrelated allocation. V now checks [per-owner spare capacity](../../docs/Ownership.md#spare-capacity-on-a-public-exit) and [uses it for retries](../../V/LinearSpare.lean). A larger lower bound on spare alone cannot rank implementations for all larger requests. This experiment found no checker defect.

The [main regression](../../tests/readiness.py) makes the two preparations replaceable providers with the same declared budgets. It checks the later retry under live and released scratch and the minimum initial credit needed for the whole pool. [The results](../../docs/Modularity.md#why-the-rest-of-the-pool-needs-checking) show how a layout difference changes both the data and the price of the remaining work.

## A second use of the same test

For [telemetry](../../trials/06-telemetry/REPORT.md), consider only the proposed implementation that defers the first mark, closes by releasing state, and can overwrite a preceding word without reading or modifying its bits in place. Fix the first threshold at zero and the second reading and threshold at six. Vary the first reading over all 31-bit values. Immediate close leaves that reading intact. Continuing requires writing its specific marked value. The state accessible to the second tick must distinguish all those values. A gap needs at least one additional state because the second reading must then remain unmarked.

One word suffices for that payload. Zero means no pending reading and the other states use the marked word, including the marked encoding of reading zero. A flag alone loses the value needed for the write. This argument excludes hidden access to the first word, says nothing about the storage of the position or ownership, and gives no general lower bound on V cells. It suggests a test for the design before adding syntax.

## What transfers from the neighboring work

The source notes below live under `../fresh/complexity/` relative to the V root. The experiment has no dependency on that checkout.

| Source | Decision |
| --- | --- |
| `what-crosses-the-cut/README.md`, `structural-complexity/returning.md` (DT9) and `bank-memory.md` (DT90) | Borrow the test method. Hold the future calls fixed and look for two histories that a proposed summary merges too early. A single separating client suffices to reject that summary for those observations. |
| `structural-complexity/calls.md` (DT1) and `prices.md` (DT80) | Keep exits and costs tied to one realizable implementation when comparing compiler candidates. Taking the cheapest branch or resource from each candidate can describe a plan nobody implements. V already has [path-sensitive effects](../../docs/ResourceFlow.md). There is no need for a new optimizer to run this test. |
| `structural-complexity/online.md` (DT10) | Decline the general substitution test. Its probes can be repeated for free when forced, local work is free and inputs are independent. V charges execution, shares storage, mutates owners and checks grants before entry. The existing [substitution theorem](../../V/NestedSubstitution.lean) explicitly lists its observations. |
| `update-cost/README.md` and `complexity-field-test/promise/timing.md` | Measure the cost of updating saved state and closing it at each prefix. Circuit gates and unrestricted transitions in these models give no V step or cell bounds. |

A practical acceptance test for a new contract is to name the client decision it justifies, vary one unrelated resource, then replay the same suffix. Keep the counterexample if the decision changes. No requirement follows to expose every private distinction to clients.
