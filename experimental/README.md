# Isolated experiments

Run these studies separately. Neither contributes syntax, compiler assumptions, public resource contracts or a dependency of the normal test suite.

| Study | Observation | What would justify a language feature? |
| --- | --- | --- |
| [Readiness after another allocation](continuations/README.md) | A later scratch allocation distinguishes two arrays that can currently satisfy the same requests. | A client needs a conditional guarantee that works across unrelated storage changes and cannot be expressed by existing capacity contracts. A reusable unconditional readiness flag fails this test. |
| [Computational economy](economy/README.md) | Two allocations can have different external value even when both executions balance every credit. | Independent programs need the same enforceable obligation, with an explicit source of funding, a settlement rule and a checked counterexample to the current receipts. Prices and utility remain external policy. |

The [in-place capacity guarantee](../docs/Ownership.md#spare-capacity-on-a-public-exit) depends only on the selected owner's allocation and initialized length. A sibling can consume free pool cells without invalidating that guarantee. This is why it can be published today.

Before promoting a proposal, try implementing it with ordinary V functions. If a compiler rule is still needed, identify the invariant that unrelated clients can share, demonstrate the failure without it and check that the revised rule composes across calls. Keep a workload-specific proof beside its examples when the program already runs under general rules.
