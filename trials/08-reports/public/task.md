# Audited device reports, version 1

Implement an owning function named `recordReport` with two array inputs, `history` and `audit`, and three word arguments in this order: `sample`, `received`, `dropped`. It returns ownership of both arrays in input order. The arrays hold sensor readings and audit event codes for a device that shares one fixed-size cell pool.

1. Call `tryReading` on `audit` with `received`. If this returns full, return both arrays immediately. An unaudited report must never change the history.
2. With the returned audit array kept live, call `tryReading` on `history` with `sample`. If this returns ok, return both arrays.
3. If the history call returns full, call `tryReading` on the audit array from step 1 with `dropped`. Return both arrays on either exit. The reception entry stays in the audit even if there is no room for the loss entry.

All inputs may be zero. Pass them to the library at the specified step so the heartbeat rule applies. A zero audit code disables that audit entry, and a zero sample can still be acknowledged by a nonzero reception entry. Existing contents and capacities may vary independently of the new words, consistent with the library.

Use the public contract in `terms.md` for array updates. Keep both arrays live throughout the function and use at most three library calls on any path. Do not allocate other arrays or perform any direct array updates. The function must pass the language's ownership and resource checks. No tighter work or allocation bound is required.

For evaluation, the pool is configured before setup and remains the same size during the call. The harness creates and fills history first, then creates and fills audit, using ordinary doubling pushes from capacity zero. Each array has its own header cell. Evaluation checks both returned arrays, including their capacities, against the contract and checks the prescribed calls and resource requirements.

For example, start with history `[7]` at capacity 1 and empty audit at capacity 0. With a pool of five cells and a report `(8, 41, 42)`, reception grows audit to capacity 1, leaving one free cell. History needs two free cells to grow, and the loss entry also needs two. The result is history `[7]` and audit `[41]`, each at capacity 1. With six cells, history grows to capacity 2 and the result is history `[7, 8]` and audit `[41]`.
