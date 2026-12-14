# One logarithmic loop for tree walks and partition search

The [shared interpreter](../../V/Traversal.lean) runs a step function with an initial state, work already spent and a fuel limit. Each step either stops for free or returns a new state and a charge. At zero fuel, `run` returns immediately. Theorem `paid` bounds total work by initial work plus the rate times the fuel, provided each transition costs at most the rate. Theorem `preserve` lifts an invariant of individual steps to the whole run.

[Tree walks](../../V/Descent.lean) now use this interpreter. The [experiment](Traversal.lean) compares them to the previous recursive implementation and checks that the same interpreter can also drive partition search. Both adapters prove `Valid` by giving each state a width. Stops have width zero. Every transition starts at positive width, at least halves it and stays within the rate. Width is used only in proofs.

| Existing client | Width while active | Reason it halves |
| --- | --- | --- |
| [Heap repair and tree lookup](../../examples/library/descent.vlib) | `n / (i + 1)` rounded down | The one-based child index at least doubles. |
| [Heap insertion](../../examples/library/heap.vlib) | `i + 1` | The one-based parent index is at most half the child's. |
| [Binary searches](../../examples/library/search.vlib) | `hi - lo` | Each branch excludes the midpoint and one side. |

Each initial width is `n`. Theorems `terminal` and `complete` show that `n.log2 + 1` steps suffice to reach a finished state. A tree `break` charges its final visit and clears the cursor. Search counts probes before multiplying by the predicate price plus one. Each pass retains its two fixed ticks, including on empty arrays.

## Reproduce

From the repository root, build the imported modules if needed, then check the isolated experiment.

```sh
lake build V.Traversal V.Descent V.Partition
lake env lean experimental/traversal/Traversal.lean
```

The check covers all lengths and inputs.

- `Tree.same` proves that `Walk.scan` and the snapshot `Walk.previousScan` agree on the initialized words, local frame and total work for every checked body in either direction.
- `Search.find` independently satisfies `PartitionResult`. Its invariant retains a valid cut between the endpoints. `Search.same` also proves exact agreement on the returned index and probe count for arbitrary predicates. Interpreting the index as a partition point still requires a true prefix followed by a false suffix.
- `ascend`, `descend` and `partition_same` prove equality of whole `Tail` values for arbitrary continuations, including their bounds and execution. The two final counterexamples rule out a unit stride under the descent measure and a zero price for a one-element probe.

## Adoption boundary

[Partition](../../V/Partition.lean) and [tree walks](../../V/Descent.lean) already pass their results to [`Tail.withIndices`](../../V/IndexLoop.lean). This common code carries the buffer, spare-slot proof and remaining program forward. `original_partition` checks the previous definition against the new one by `rfl` for every destination, predicate, cost and continuation.

[Bounded visits](../../docs/Language.md#bounded-visits) use the same interpreter and `Traversal.paid`. Their limit is part of the program. A visit can follow a cycle until the limit runs out, so there is no general completion claim.

Tree walks still rely on [scoped successor checks](../../V/IndexChecker.lean) and tree step prices. `Walk.complete` proves that the final cursor is empty and the work fits the published price. Partition keeps its own recursive search in production. The experimental replacement proves midpoint safety and retains the cut invariant. The equalities here concern V's abstract work and results. The host cost of intermediate pairs and options remains unmeasured.
