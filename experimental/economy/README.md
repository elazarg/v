# What does a refusal cost?

**Drop the unused scratch array before asking the log to grow.** On the
[nine-cell client](../../examples/library/telemetry.v), that one change gets
the same readings recorded in 106 steps instead of 110. With 106 available,
V rejects the original program before execution.

This is an opt-in reply to [What does a caller buy?](../CAREFULLY_INVESTIGATE.md).
From the V root with an existing build, run

```sh
python3 -B experimental/economy/replay.py
```

The [replay](replay.py) accepts an optional path to the V binary. It runs
`check` and `trace` on temporary copies and compares both starting traces
with their checked-in versions. All deadlines and prices below are external
to V. Steps are abstract work units. Elapsed CPU time isn't measured.

## Paying for an answer

In the [first trace](../../examples/library/telemetry.out), the pool has
96 free steps before the call and 92 afterward. The body reserves 46,
spends three and returns 43. Dispatch costs one more. The caller pays four
steps, gets `full` and can still use the original log `[10]`. Only unused
funding comes back. A caller interested solely in the append got none.

The old log must stay live while its two-cell replacement is acquired.
Scratch takes the eighth of nine cells. Release it and the replacement fits.
All four runs finish with log `[330, 20]` and readings `[20, 30, 40]`.

| Pool cells | When scratch is dropped | Scratch cell-steps | Total work |
| ---: | --- | ---: | ---: |
| 9 | Before requesting growth | 0 | 106 |
| 9 | After one refusal, as in the example | 4 | 110 |
| 9 | After two identical refusals | 8 | 114 |
| 10 | After successful growth | 39 | 106 |

Scratch occupies one header throughout the work strictly between its
creation and drop. We exclude those two commands from the cell-step count
and include them in total work. Every row passes at the indicated budget
and fails preflight one step below it. The ten-cell control keeps scratch
live longest without blocking growth. Charging for occupancy alone would
miss which client lost an opportunity.

A first refusal can tell a caller when to surrender something it still
values. Here scratch has no further use. The second unchanged request adds
no information about this deterministic allocation. **Retry after changing
the request or the room available to it.** Keep the handler if the caller
cannot predict the outcome. A denied step grant never enters the callee and
cannot select that handler.

## When the same work buys different results

Suppose a consumer can use the first log word only if its read completes by
step 69, inclusive. Count from the start of the pool. Add two one-step reads
to [the batch client](../../examples/library/contract-log.v). Read the
independent sample either before calling `recordBatch` or after reading the
released log. The sample is 20 either way. The log is always `[80, 20]`.

The [three provider variants](../../tests/nested.py) use the same published
contract. These six runs agree on the public ownership and contract
summaries, pool bound of 109 steps, nine cells and four frames. Each batch
requires 90 credits. The faster variant omits a zero check and is tested
here only with positive limits.

| Provider | Batch spent | V refund | Log read first | Sample read first | Total work |
| --- | ---: | ---: | ---: | ---: | ---: |
| No zero check | 51 | 39 | 67 | 68 | 70 |
| Original | 53 | 37 | 69 | 70 | 72 |
| Extra local | 57 | 33 | 73 | 74 | 76 |

With the original provider, defer the sample read. Setup costs 13 steps,
the batch 53, release two and the read one. The consumer can use 80 at
step 69. Doing the independent read first misses the deadline at the same
total cost. With a deadline of 70 both orders work. Keeping the requests
and their order fixed, switching providers can also lose the deadline.
The public bound alone cannot promise this delivery time. These are
observed schedules, with no elapsed waiting or interest.

## Who covers an overrun?

V [returns the unused credits](../../examples/library/contract-log.out).
Suppose a separate agreement charges 60 for each completed batch.
Keep the full entry grant and account for setup, release and cleanup
separately. In the three rows the buyer recovers 30 and the provider
retains 9, 7 or 3. Manually replacing both calls to `recordAttempt` with
its body lowers the original batch grant to 88 and cost to 51. A charge
tied to the outer batch survives that edit. A payment triggered by each
helper call would disappear.

**A fourth sample breaks the price.** Push 50 into the last spare input
slot. The original provider still fits nine cells, produces `[130, 20]`
and spends 67 of 108. A buyer paying 60 expects 48 back, but V returns only
41. The provider needs seven credits from elsewhere.

The replay gives one hypothetical provider a separate balance and settles
each batch before the next. The three-sample batch followed by the larger
one takes that balance from zero to seven to zero. Reversing them fails at
the first settlement unless the provider starts with at least seven.
Identical total work and total charges can hide an unfunded promise. For
a known sequence, the minimum initial reserve is the largest cumulative
excess of costs over charges at any prefix, including the empty prefix.

## Who can spend the seven?

The replay models a single account with one current handle. Each settlement has an explicit minimum refund. The account remembers which trace occurrences it has settled, even across a transfer. This checks replay within one simulated account. Python object identity cannot authenticate a receipt or prevent another account from using a copy. The first
holder pledges the seven credits for another job and transfers the account.
The old handle can no longer cancel the pledge. The new holder cannot close
the account or use the pledged seven for the larger batch. Cancelling the
unstarted job releases the seven. Now the holder can cover the shortfall
and close the empty account. A further settlement fails.

After each accepted transition the replay checks that initial capital and
admitted grants equal spent work, buyer refunds, free balance and pledges
combined. At closure, 198 funded credits equal 120 spent plus 78 refunded.

**Try charging 60 on refusal.** With seven cells the batch needs 88, spends
18 and returns 70. A fixed charge of 60 would return only 28. Which part of
that refund can a caller count on?

The [original provider](../../examples/library/contract-log.vlib) has an
inferred debit bound of 18 on `ContractLog.Refused`. Its public declaration
omits that bound. The replay checks a buyer using `call contract recordBatch`
and confirms that V rejects the buyer's attempted refusal bound of 19.
It then adds this clause to a temporary copy of the provider.

```v
on Refused net_debit <= 18;
```

The same buyer now proves 19, including its own dispatch. Tightening the
buyer's bound to 18 fails. In the simulated agreement the published provider
bound protects at least 70 of the 88 requested credits. The model rejects a
refund of 28 before booking any funds. Successful batches in this agreement
have a minimum refund of zero. The model excludes receipts with outstanding
held credits. Account operations are hypothetical and unpriced. They confer
no rights in V and incur no debt.

The general [funding proof](../../V/Funding.lean) already handles the
minimum reserve for a fixed sequence of credit transfers. A sale would also
need an agreement on the price, who supplies any shortfall and who may
settle each receipt. The examples give no reason to add a value scale to
V's ledger.
