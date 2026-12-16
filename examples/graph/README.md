# Kruskal with a retryable report

Run from the repository root.

```sh
.lake/build/bin/v check examples/graph/kruskal.vlib
.lake/build/bin/v check examples/graph/kruskal.v
.lake/build/bin/v trace examples/graph/kruskal.v
python3 -B tests/graph.py
```

The library accepts undirected edges with unsigned word weights. For a
minimum spanning forest of the entire input, offer every edge in
nondecreasing weight order with valid endpoints. Disconnected graphs are
allowed. The session stores one parent or component size per vertex,
the last accepted weight, and the high and low words of the selected
weight total. Union by size and path halving keep lookups logarithmic.
The vertex count is the initialized array length, within the source
language's size limit and the representation's maximum of 2³¹ vertices.

| Verdict arm | Code | Effect |
|---|---|---|
| left | 1 | Join different components and add the edge weight. |
| left | 0 | Ignore a redundant edge but advance the ordering boundary. |
| right | 2 | Reject an invalid endpoint before comparing weights. |
| right | 3 | Reject a weight below the previous accepted weight. |

`offer` returns a new session and the tagged verdict. `record` appends
the verdict code to a caller-owned audit log. A rejected edge leaves the
session intact. `finishGraph` writes the total to the first two report
words and preserves any suffix. Its short-report arm gives the session
back, allowing more edges, a retry or an explicit discard.

The example deliberately offers a redundant edge of weight 18 followed by
an edge of weight 17. Rejecting that edge leaves room for the final edge
of weight 4294967295. The total of the selected weights is 4294967315,
reported as `[1,19]`. The first report has one slot, so the caller grows it
and retries.

The static quote covers both report paths with 1606 steps, 45 cells and
three frames. The source delivery claim checks the exact report, verdicts
and forest for this client with 597 steps, at least 26 cells and three
frames. General graph correctness is tested separately. The Python
oracle computes connectivity by traversal and minimum weight by Prim's
algorithm, then checks the parent structure and root sizes.
