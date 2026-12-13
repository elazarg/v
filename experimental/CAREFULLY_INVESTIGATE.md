# What does a caller buy?

**Status — open question.** Keep this investigation outside the compiler, the trusted resource model and the language roadmap. Start with existing traces. Adopt nothing unless an experiment changes a concrete programming decision.

Treat a call as a purchase of an outcome. Which rights does the caller surrender, what must the callee deliver on each exit, and when can the caller use it? A caller can buy a transformation while lending the callee exclusive access to an array. The loan describes access to the input. The purchase describes why the caller parts with resources.

The distinction matters even for a routine that returns nothing. A caller might buy a committed write, the release of a resource, or a funded right to continue later. On refusal, it might buy a decision and the guarantee that an input remains intact. Check which promises V actually proves. Some of our library behavior is still specified only by examples and tests.

## What V already measures

The [receipt proof](../V/Owned.lean) gives the following accounting at settlement.

```text
held on entry + fresh grant = held on exit + spent + returned
```

Two calls show why the grant alone tells us little about a price.

| Call | Fresh grant | Held on entry | Spent | Returned | Held on exit |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Settle two reservations](../examples/library/settlement.out) | 9 | 68 | 77 | 0 | 0 |
| [Record a batch](../examples/library/contract-log.out) | 90 | 0 | 53 | 37 | 0 |

The tickets already carry funding. Counting it again at settlement charges twice. In the batch example the caller recovers 37 credits. Only the [guaranteed portion of a refund](../docs/Ownership.md#nested-calls-through-a-contract) can fund a nested continuation before settlement.

Keep four quantities separate in any experiment. **Funding** admits the call. **Cost** measures the resources consumed. **Price** specifies what the buyer gives up under an agreement. **Value** depends on what the buyer can do with the result. V currently has no independent seller account earning the difference.

## When would interest make sense?

Start with a purchase paid in full at entry. If delivery comes late, the result may lose value even though nobody owes anybody credits. Conversely, immediate delivery with payment deferred creates a financing question even if the result never loses value. Prepayment can also finance the provider. Identify who advances what to whom before choosing an interest rate.

Consider three separate experiments.

1. **Earlier delivery.** Give a client a deadline and an operation it can perform only after the result arrives. Move delivery across the deadline while holding total work fixed. Record whether the operation remains possible. A deadline can produce a sudden loss of value that a smooth discount rate misses.
2. **Capacity held over time.** Compare reserving early with reserving on demand. Let a sibling request storage during the interval. Measure occupied cell-steps and the sibling's actual success. Run a control with no competing request. In a synchronous call where nobody else can use the funds, a large grant alone establishes no lost opportunity.
3. **Deferred payment.** Name the payer, payee, principal, due event, clock and source of repayment. Try cancellation and indefinite suspension. If waiting can increase the obligation without bound, what finite entry guarantee could cover it? Try a prepaid cap or an explicit refusal before permitting debt.

Abstract steps can order events in a sequential trace. They do not measure elapsed time while a task waits. Use an explicit schedule for waiting experiments. Keep any discount function or rental tariff external to the ledger. A change in valuation cannot create a spendable credit.

## Could a library retain the savings?

The [provider comparison](../tests/nested.py) offers a small first experiment. Three implementations admit 90 credits and spend 51, 53 or 57 on the same batch. Replay two **hypothetical** agreements on those receipts.

| Agreement | Caller gives up | Provider retains |
| --- | ---: | ---: |
| Return unused funding | 51, 53 or 57 | 0 |
| Fixed charge of 60 | 60 | 9, 7 or 3 |

In the second simulation the caller gets 30 back in each run. Keep the 90-credit entry gate. The example price of 60 covers these traces only. A general fixed-price contract must explain who funds a more expensive legal execution.

Model retained credits with an explicit linear owner. Try spending the balance on a later call, transferring the owner, cancelling and closing it. Check conservation after every transition. Never divert credits already promised for cleanup or refund. Repeat with an inlined implementation. If removing a call boundary changes who gets paid, the agreement needs a boundary that survives optimization.

## Decision rule

Use the [continuation experiment](../experiments/continuations/README.md) as a template. Find a pair of executions that the current summary treats alike, supply the same future requests and show exactly which decision changes. Compare against ordinary grants, held credits, explicit deadlines and per-owner guarantees first.

If the only change is how a caller ranks already feasible plans, keep valuation in a tool or library. Consider a language feature only if a real client needs an enforceable promise that existing ownership and resource contracts cannot express. A useful negative result is that V can support a purchase without knowing what it is worth.
