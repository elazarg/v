# Observatory sign-ups

Write one V2 client for a telescope scheduler. Each of 32 half-hour slots may be assigned once. Advance applicants choose from the initial free slots. Maintenance then releases an additional mask of slots, disjoint from the initial mask. Walk-ins choose from the remaining and newly released slots. Process each list in order, even when a request is zero or all slots are taken.

## Submission before execution

Work from this brief, Interface.md and the frozen public guide only. Write `client.v2` and `Prediction.md` in your assigned directory. Use plain file editing, reading and hashing only. Do not inspect provider source, compiler internals, repository examples, other work areas or external sources. Do not run V2, another evaluator, scripts or tests. Freeze both files with `sha256sum client.v2 Prediction.md > FIRST.sha256` and report completion. A separate scorer runs the checks. Leave your first attempt intact.

## Client

Use only `use "provider.vlib";` and a bare `pool { ... }`. Begin its body with these lines verbatim, without indentation. They form one replaceable input block.

```v
word free = 2147483669;
word released = 10;
array advance;
push advance 21;
push advance 5;
push advance 8;
array walkins;
push walkins 14;
push walkins 2147483664;
push walkins 8;
```

Hidden inputs replace this whole block. Masks and requests may be any unsigned 32-bit literals subject to disjointness above. Each array has independently zero through three literal pushes. The rest of the source stays fixed.

Start with an empty award history. Use the library's start, assign and finish for each wave, making one assign call per application. Between waves, save the remaining mask for reporting, add the released slots and reuse the first award array. Compute the count of unsuccessful applications from the final awards. Handle empty waves too. Do not reimplement the provider or hard-code results.

Drop exactly four arrays, in this order

1. The unchanged advance list.
2. The unchanged walk-in list.
3. The combined award history, including zeros.
4. A report with three words giving the remaining mask **before** release, the final remaining mask, and the total number of unsuccessful applications.

Release all other owners.

## Prediction and scoring

- Give one numeric line `budget S C F` with integer counts of V2 steps, pool cells and simultaneous frames. This should suffice for every allowed input and conforming provider. Show a short calculation from the public ceilings and client operations, accounting for logical growth, calls, temporary storage and cleanup. Conservative rounding is fine. No exact debit, minimum or private algorithm prediction is needed.
- Predict all four dropped arrays in decimal for the supplied example at every pool size from C up, assuming the intended provider behavior. State the final live cells, outstanding frames and pending obligations. Distinguish what resource conformance guarantees from what requires checking the data.
- Passing requires the frozen source to meet the task above, the prediction and calculation to be correct, and `v2 portable client.v2 S C F` and `v2 verify client.v2 S C F --drops ...` to succeed with the same budget for each test case under both intended providers. Verification checks the entire drop sequence against an independent oracle across all larger pools. A price-conforming provider with incorrect data is a negative control. The public drop prediction must detect its error, while portable admission still succeeds.
