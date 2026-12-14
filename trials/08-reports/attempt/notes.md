# Implementation notes

`kit/v check client.vlib` passed on its first invocation. It inferred a grant of `7*capacity + 51`, a peak of `8*capacity + 4` extra cells, and three frames. The report lists `uses contract tryReading`.

The first diagnostic came from the optional public example smoke trace, which rejected the pool client's leading import with `smoke-five.v: line 1: expected 'fn', 'pool', or 'terminal', found 'use'`. A pool with no imports could be traced, but the example trace through the imported library remains unverified locally.

The input and return pair is ordered history, audit. Projecting the active owner keeps the other owner live in the same pool. The implementation relies on the public `ok` and `full` exits, the zero-word heartbeat, and the unchanged owner on refusal. Each provided word goes straight to the public provider at its prescribed step. The client relies only on the public `reading.vlib` contract and has no private dependencies.
