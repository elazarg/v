# Algorithms under a budget

Run `lake build` from the repository root. Each library below has a runnable client and a separate test of its answers. V checks resource bounds. The tests compare values and failure behavior against independent implementations.

| Problem | Library | Run or inspect | Reference check |
| --- | --- | --- | --- |
| Maintain a median as samples arrive | [Two heaps](library/median.vlib) | [Client](library/median.v) · [Trace](library/median.out) | [Sort accepted samples](../tests/median.py) |
| Find connected components | [Disjoint sets](library/forest.vlib) | [Client](library/forest.v) · [Trace](library/forest.out) | [Relabel every vertex](../tests/forest.py) |
| Choose a minimum spanning forest | [Streaming Kruskal](library/kruskal.vlib) | [Client](library/kruskal.v) · [Trace](library/kruskal.out) | [Reachability and Prim](../tests/kruskal.py) |
| Compute Levenshtein distance | [Single mutable row](library/distance.vlib) | [Client](library/distance.v) · [Trace](library/distance.out) | [Full matrix](../tests/distance.py) |
| Search for an approximate substring | [Temporary row](library/fuzzy.vlib) | [Client](library/fuzzy.v) · [Trace](library/fuzzy.out) | [Observe each exit](../tests/fuzzy.py) |
| Frame binary payloads | [COBS codec](library/cobs.vlib) | [Client](library/cobs.v) · [Trace](library/cobs.out) | [Block codec and malformed records](../tests/cobs.py) |

## Which samples count?

```sh
lake exe v explore examples/library/median.v --cells 14,15,17
```

The stream is `8, 2, 17, 5, 11, 7`. This client keeps going after refusal and retries only the last sample, once, after dropping a staging buffer. The two middle values give an exact median even when their sum would overflow. An odd count repeats the same value.

| Cells | Initially refused | After retry | Total work |
| ---: | --- | --- | ---: |
| 14 | 11 and 7 | Five samples, middle pair `[7, 7]` | 518 |
| 15 | 7 | Six samples, middle pair `[7, 8]` | 683 |
| 17 | None | Six samples, middle pair `[7, 8]` | 657 |

A private `Median` pairs a max-heap with a min-heap. At even length the next value belongs in the lower half if it is small enough. Otherwise we first append the upper heap's minimum to the lower heap. Only **after** that append succeeds do we replace the minimum with the new value. The odd case reverses the roles. A failed growth leaves both heaps intact. The caller must resupply the refused word.

At 15 cells, find the `sample` call that spends 29 and returns 48. The retry spends 124. At 17 cells the retry sees `Ready` and spends three steps without inserting a duplicate.

## Can a library hide the graph?

```sh
lake exe v check examples/library/forest.vlib
lake exe v trace examples/library/kruskal.v
```

The disjoint-set array holds one word per vertex. A high bit marks a root whose other bits encode size minus one. Union by size means that whenever a vertex gains a level, its component at least doubles. Find follows at most `bits(n)` links and compresses the path. Direct callers must initialize at most 2³¹ vertices, preserve the length and leave writes to the library.

Kruskal hides the array inside a linear owner. Supply undirected edges in nondecreasing weight order. Each `Chosen` edge joins two components. A `Redundant` edge still advances the weight threshold. The client skips invalid endpoints and out-of-order edges, so the minimum applies to the admitted stream. Disconnected vertices are allowed.

The client chooses weights 10, 10 and 4294967295. The final two words `[1, 19]` mean 2³² + 19. Three saved words hold the previous weight and both halves of the total. A short report returns the live session for retry or disposal. Look for `held=3` before disposal and `held=0` afterward.

## Who pays for the row?

```sh
lake exe v trace examples/library/distance.v
lake exe v explore examples/library/fuzzy.v --cells 20,21,23
```

For text `[9, 1, 2, 4, 8]` and pattern `[1, 2, 3]`, transforming the entire text costs three edits. The best substring needs one. The distance kernel uses one caller-supplied row of four initialized words. In substring mode, each new row begins at zero so a match may start anywhere. The result is the minimum last column seen across all rows.

The second library allocates that row for one call. Its `limit` includes the initial column. It rejects a pattern that would exceed the limit before allocating. Here 16 cells hold the inputs and report, two more hold staging, and the row needs five including its header. With 20 cells both attempts fail and the report stays `[99]`. With 21 cells dropping staging makes the retry possible. With 23 cells the first call succeeds. No scratch survives any return.

## Can bad data leave a partial record?

```sh
lake exe v trace examples/library/cobs.v
```

The codec represents each byte as one word. It uses Consistent Overhead Byte Stuffing to encode `[7, 0, 8]` as `[2, 7, 2, 8]`, excluding the wire delimiter. The client passes the returned length into the decoder, then deliberately includes a fifth word, 999. Both calls return control normally. The second result is the error sentinel `4294967295` and the previous output survives. Both directions validate the input and destination extent before the writing pass.
