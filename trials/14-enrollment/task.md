# Enroll in two rosters

Use only the roster interface and the public language documentation. Write `client.vlib` importing `roster.vlib` and exporting only `enroll`. Use `call contract` for every provider operation. Keep the arrays in their original order.

```v
own fn enroll(array, array, word id) returns (array, array)
prove {
  progress with 0 free_cells;
  grant <= 100*capacity + 200, frames <= 3;
} { ... }
```

Ensure the identifier belongs to **both** rosters. Inspect the first using inquire. If full, stop immediately. Otherwise inquire on the second while keeping any first offer open. If either refuses, release every open offer. On success accept each open offer with the queried identifier. An existing occurrence already counts as success. Preserve all original entries and their order. Do not remove duplicates or change allocations except as a consequence of these operations. Clean up every offer, including on cancellation. No direct edits or other provider operations.

Before seeing any checker output, predict the final contents, capacities and held credit with these inputs. A pool has two fresh arrays holding [7] and [9] with capacity one each. It enrolls 42, once, with six cells and again from scratch with seven cells. Each pool constructs the arrays and pushes the two literals for six steps, calls enroll with a literal, then drops both arrays for two more steps. It has three frames. Explain whether a draw of six suffices and give one common sufficient draw using your published budget. No need to minimize. Explain which predictions depend on the behavior specification.
