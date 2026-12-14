# One logarithmic loop for tree walks and partition search

**Adopted.** [Partition](../../V/Partition.lean) now hands its indexed pass to [`Tail.withIndices`](../../V/IndexLoop.lean), as tree walks already do. The search supplies the new local word and the charge. The common code carries the buffer, spare-slot proof and remaining program forward. `original_partition` in [Traversal.lean](Traversal.lean) checks the previous definition against the new one by `rfl` for every destination, predicate, cost and continuation. The midpoint algorithm and V source syntax stay unchanged.

**Experimental.** Can the same interpreter drive both algorithms? `run` takes a step function, state, work already spent and fuel. A step either stops for free or returns a successor and a charge. `Valid` requires a positive current width for a charged step, at most half that width afterwards and a charge within the rate. A stop requires width zero. Width is used only in proofs.

| Existing client | Width while active | Reason it halves |
| --- | --- | --- |
| [Heap repair and tree lookup](../../examples/library/descent.vlib) | `n / (i + 1)` rounded down | The one-based child index at least doubles. |
| [Heap insertion](../../examples/library/heap.vlib) | `i + 1` | The one-based parent index is at most half the child's. |
| [Binary searches](../../examples/library/search.vlib) | `hi - lo` | Each branch excludes the midpoint and one side. |

Each initial width is `n`. Theorems `terminal` and `complete` show that `n.log2 + 1` steps suffice to reach a finished state and bound charges by the rate times the fuel plus initial work. A tree `break` charges its final visit and clears the cursor. Search counts probes before multiplying by the predicate price plus one. Each pass retains its two fixed ticks, including on empty arrays.

## Reproduce

From the repository root, build the imported modules if needed, then check the isolated experiment.

```sh
lake build V.Descent V.Partition
lake env lean experimental/traversal/Traversal.lean
```

The check covers all lengths and inputs.

- `Tree.same` proves equality of the initialized words, local frame and total work for every checked body in either direction.
- `Search.find` independently satisfies `PartitionResult`. Its invariant retains a valid cut between the endpoints. `Search.same` also proves exact agreement on the returned index and probe count for arbitrary predicates. Interpreting the index as a partition point still requires a true prefix followed by a false suffix.
- `ascend`, `descend` and `partition_same` prove equality of whole `Tail` values for arbitrary continuations, including their bounds and execution. The two final counterexamples rule out a unit stride under the descent measure and a zero price for a one-element probe.

## Adoption boundary

The loop could replace the recursion and accounting inductions in [`Walk.go`](../../V/Descent.lean) and [`search`](../../V/Partition.lean). The adapters still need the [scoped successor checks](../../V/IndexChecker.lean), the tree step prices, a safe midpoint and the cut invariant. An ordinary V function cannot supply an arbitrary Lean step and proof. The experiment removes no syntax and establishes no heap-ordering theorem.

Keep the larger change isolated. Two recursive functions become one, but the cursor and interval adapters still need separate proofs. The experiment also introduces intermediate pairs and options. Its equalities concern V's abstract work and results. Host allocation and runtime remain unmeasured.
