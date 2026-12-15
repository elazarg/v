# Enrollment predictions

These are the predicted results when `enroll` returns with a sufficient draw, before the two drops.

| Pool cells | First roster | First capacity | Second roster | Second capacity | Held credits |
| ---: | --- | ---: | --- | ---: | ---: |
| 6 | `[7]` | 2 | `[9]` | 1 | 0 |
| 7 | `[7, 42]` | 2 | `[9, 42]` | 2 | 0 |

The two initial rosters occupy four cells, including one header apiece. Since 42 is absent, the first inquiry reserves one slot. It needs two free cells for the replacement block while the old block is live, then frees the old capacity-one block. The first offer stays open and the two owners occupy five cells.

With six cells, the second inquiry has only one free cell for its two-cell replacement and returns `Full`. Releasing the first offer preserves its enlarged capacity and original contents. With seven cells, the second inquiry has the two cells it needs. Accepting both offers appends 42 to each roster. A one-slot reservation holds two credits while open, so the first open offer holds two credits and the two open offers in the seven-cell pool hold four together. Release or acceptance settles every offer. After the two drops, no roster owners or held credits remain.

A draw of six pays for setup and leaves nothing for the dispatch of `enroll`. For either pool, the entry capacity index for the published grant is `4 - 1 = 3`. The call needs at most `100*3 + 200 = 500` liquid credits, and the literal argument is free. A draw of **508** covers six steps of setup, the entire call allowance and two drops. The three frames meet the published cap.

The bounds give sufficient credit, frames and free space to return. The choice of exit, resulting data and capacities depend on the roster behavior specification and ordinary reservation's growth and copy rules. The held-credit predictions follow from the `pending` payload, the one-slot reservation rule and the behavior of acceptance and release.

I consulted `docs/Language.md`, `docs/Ownership.md`, `docs/Modularity.md`, `docs/ResourceFlow.md`, and `docs/Guide.md`.
