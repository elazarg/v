# Isolated experiments

Run the exploratory replays separately. The main build has no dependency on this directory. Two results from the readiness study now live in the main project, the [theorem for arbitrary free space](../V/OwnerObservations.lean) and a [regression for swapping providers](../tests/readiness.py). Both use existing V operations.

| Study | Observation | What would justify a language feature? |
| --- | --- | --- |
| [Virtual device](device/README.md) | A hosted V controller exchanges bytes with a virtual sensor and lamp, including partial output and failure. | Compare the same checked controller on a freestanding target. Keep device-specific startup and shutdown policy in the adapter. |
| [One scan for words and pairs](generic/README.md) | The same traversal works with two layouts and two comparison policies. Changing the comparator can change the answer and the refund. | Check two instantiations in one library and make incomplete records visible to the client. |
| [LLVM feedback](llvm/README.md) | Folding additions, eliminating guards and reusing checked loads saved V steps. A store through a potentially equal address makes reuse unsound even when the final buffer agrees. | Validate a family of memory rewrites with a shared proof of address separation. Keep semantic validation, V pricing and target observations separate. |
| [Ticket representations](modularity/README.md) | An unchanged adapter passes replacement across two private layouts. Splitting the calls exposes different amounts of liquid credit. | A client must keep a live ticket across calls. Explicit exports now hide internal helpers. A client retaining a ticket still needs a guarantee about its obligations. |
| [Logarithmic traversals](traversal/README.md) | Tree walks and bounded visits now share an interpreter. The experimental partition adapter preserves the result and probe count. | Before replacing the existing partition implementation, measure host costs and identify a client that benefits from the change. |
| [Readiness after another allocation](continuations/README.md) | A later scratch allocation distinguishes two arrays that can currently satisfy the same requests. | A client needs a conditional guarantee that works across unrelated storage changes and cannot be expressed by existing capacity contracts. A reusable unconditional readiness flag fails this test. |
| [Computational economy](economy/README.md) | Two allocations can have different external value even when both executions balance every credit. | Independent programs need the same enforceable obligation, with an explicit source of funding, a settlement rule and a checked counterexample to the current receipts. Prices and utility remain external policy. |

The [in-place capacity guarantee](../docs/Ownership.md#spare-capacity-on-a-public-exit) depends only on the selected owner's allocation and initialized length. A sibling can consume free pool cells without invalidating that guarantee. This is why it can be published today.

The [economy control](economy/README.md#who-can-spend-the-seven) now checks a modular buyer with and without an explicit refusal debit. The existing `net_debit` clause expresses the enforceable part. Prices, receipt identity and settlement authority belong to the test model. The [storage study](../docs/Roadmap.md#milestone-18-results) also examined when released cells can fund a later save.

Before promoting a proposal, try implementing it with ordinary V functions. If a compiler rule is still needed, identify the invariant that unrelated clients can share, demonstrate the failure without it and check that the revised rule composes across calls. Keep a workload-specific proof beside its examples when the program already runs under general rules.
