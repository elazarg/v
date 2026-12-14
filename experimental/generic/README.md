# One scan for words and pairs

[choose.vlib](choose.vlib) returns the payload of the first record with the
best key. A single word doubles as its own payload. A pair stores the key
first. A trailing key without its payload is ignored. Zero is the fallback
when there are no complete records.

Run from the repository root with a built V executable.

```sh
.lake/build/bin/v trace experimental/generic/client.v
python3 -B experimental/generic/replay.py
```

The [replay](replay.py) accepts an optional path to the executable. In a
temporary directory it copies one layout into `layout.vlib` and one comparator
into `order.vlib`. V resolves both imports statically. The traversal and
[client](client.v) stay byte-for-byte identical. The input stays
`[7, 18, 2, 19, 2, 31, 0]` in all four executions.

| Layout | Comparator | Winning payload | Steps for whole pool |
| --- | --- | ---: | ---: |
| [Words](words.vlib) | [Smallest](order.vlib) | 0 | 223 |
| Words | [Largest](descending.vlib) | 31 | 229 |
| [Pairs](layout.vlib) | Smallest | 19 | 157 |
| Pairs | Largest | 18 | 151 |

For pairs, key 2 occurs twice. The earlier payload 19 wins the tie.
The final 0 has no payload. The replay also checks empty input, an isolated
key, ties and unsigned extremes against a reference that groups complete
records first.

## What the price covers

* `precedes` costs four steps including return. The common `better` wrapper
  allows seven, including two argument reads and its own return. The
  [expensive comparator](expensive.vlib) adds zero to its first argument.
  It checks alone at six steps. Comparing it with the reference rejects
  the increase. Linking it directly also fails because `better` needs nine.
* `choose` uses one frame and reserves `28*n + 16` for `n` initialized words.
  The first field of a pair takes a seven-step branch to save its key.
  Completing a record costs 22 steps plus six when it wins. This accounts
  for the six-step difference between the two orders in each layout.
* The owning `report` writes the result to the first initialized output slot
  if present. Its checked grant is `28*capacity + 26`, with two frames and
  zero extra cells. The replay checks each linked version against the same
  reference contract. The client's `publish` uses `call contract report`.

All four runs need **238 steps up front**. Building the arrays spends 22.
The concrete `publish` call needs 216 available at dispatch. Its refund
covers both drops. The replay checks exact receipts, peak usage of 13 cells
and three frames, and rejection with two frames or a draw of 237.

## What remains open

The layout functions pass the same resource check and produce different
groupings. V sees a flat array and a word flag. It cannot require a complete
pair, enforce a Boolean layout flag, or verify a strict order. Each
combination is linked and checked anew. There is no parameterized module
or traversal proof over arbitrary layouts here.

A sharper grant for pairs would require evidence that a seven-step key
visit alternates with a visit costing at most 28. The current bound
allows the expensive visit on every word. That bound is reachable for
single words in strictly improving order.
