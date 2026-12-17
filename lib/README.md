# V libraries

Each `.vlib` is ordinary V source. Its first line lists the public names.
Use a path relative to the client. All 12 modules can be imported together.
They export 19 fixed-length functions, three streams and five owning
procedures, plus the opaque `Stack` type.

## Sort and search

Save this client as `find.v` at the project root.

```v
use "lib/selection-sort.vlib";
use "lib/search.vlib";

pool {
  array values;
  push values 7;
  push values 1;
  push values 7;
  call selectionSort(values);

  word position = 0;
  call bisect_left(values, 7) into position;
  array result;
  push result position;
  drop position;
  drop values;
  drop result;
}
```

```sh
v=.lake/build/bin/v
"$v" check lib/search.vlib
"$v" price lib/search.vlib bisect_left 3
"$v" verify find.v 189 8 1 --drops 1,7,7 1
```

The search has a 14-step body ceiling for three words. The last command
verifies the entire program, including dispatch and cleanup, in 189 steps
and one frame for every pool of at least eight cells. The sorted array
is `[1,7,7]` and the first 7 is at index 1.

## Fixed-length arrays

Here `n` bounds every array argument and `b = bits(n)` is its binary digit
count, with `bits(0) = 0`. These are [body step ceilings](../docs/Loan.md#prices-and-guarantees).
Add the caller's argument expressions, dispatch and frame. A mutable array
cannot alias a reader. Two readers can share an array.

| Module | Public operations | Body steps in the same order |
| --- | --- | --- |
| [codec](codec.vlib) | `encode`, `decode`, `encodeTwice`, `decodeTwice` | `9n+1`, `7n+1`, `18n+6`, `14n+6` |
| [selection-sort](selection-sort.vlib) | `selectionSort` | `28n²+15n+11` |
| [search](search.vlib) | `bisect_left`, `bisect_right`, `closed_interval_count`, `contains_key`, `has_exactly` | `4b+6`, `4b+6`, `8b+29`, `8b+24`, `8b+38` |
| [heap](heap.vlib) | `smallest`, `largest`, `leaf_path_sum` | `(66b+26)n+3`, `(66b+26)n+3`, `13b+7` |
| [forest](forest.vlib) | `forest_init`, `forest_find`, `forest_union`, `forest_connected` | `3n+1`, `28b+17`, `56b+96`, `56b+70` |
| [distance](distance.vlib) | `editDistance` | `29n²+46n+47` |
| [matrix](matrix.vlib) | `multiplySquare` | `31n²+37n+15` |

- **Codec.** Supply the preceding sample for adjacent differences. The
  double transforms use a zero baseline. Arithmetic wraps at 32 bits.
- **Sort and search.** Sort unsigned words in ascending order before
  searching. For exact counts, keep the length below 2³². The two bisections
  give the first index at or above the key and the first strictly above it.
- **Heap.** Initialize the destination with one sentinel per requested
  result. Use 4294967295 for the smallest values in ascending order or
  zero for the largest in descending order. Unfilled slots retain sentinels.
- **Forest.** Initialize up to 2³¹ vertices once. Keep the length fixed
  and update the array only through the forest operations. Invalid finds
  return 4294967295.
- **Distance.** Supply a scratch row at least one word longer than the
  pattern. Mode zero compares entire sequences. Other modes minimize over
  text substrings. A short row returns 4294967295 without writing.
- **Matrix.** Use row-major square matrices, width 1 through 65536.
  Products and sums wrap at 32 bits. Each output cell is written only
  when all inputs for its dot product exist. A short reader can therefore
  leave a partially updated destination.

## Sorted insertion

[insert](insert.vlib) exports `insort_right`. It takes ownership of an
ascending array and a word. The left exit returns the extended array
with the value inserted after its equals. A caller with at least one
spare slot is guaranteed the left exit. Success adds exactly one
initialized word and leaves at least the old spare minus one. Refusal
preserves both measures and every initialized word in order. The V clauses
leave sortedness open. A [Lean proof](../docs/Refinement.md) verifies
the exact insertion and the storage needed for success against this file.
For input length `s`, the public contract includes
dispatch and allows `12s+23` steps, `2s+3` extra cells, two frames and
growth of one word. See the [client](../examples/insert.v) and
[boundary tests](../tests/insert.py).

## Stacks

[stack](stack.vlib) seals an array and exposes two measures, `depth`
and `room`, plus the sequence `items`. The top is the last initialized word. The following published
ceilings include dispatch and use one frame. Here `s` bounds the depth on
entry. A caller-supplied `saved` word has logical size zero.

| Operation | On return | Steps | Extra cells |
| --- | --- | --- | --- |
| `asStack`, `stackItems` | Transfer the allocation with both measures and all items unchanged | `s+1` | `2s` |
| `stackPush` | Left adds one word. Right preserves depth, room and items. One spare slot guarantees left. | `s+7` | `2s+3` |
| `stackPop` | Left removes one word and frees one slot. An empty stack takes the right exit. | `s+8` | `2s` |

The [exchange client](../examples/lib/stack-replace.vlib) uses the slot
freed by a pop to guarantee the next push. It proves exact depth on
either exit and unchanged items on the right using only the public
contract of `Stack`.
The [pool](../examples/stack.v) replaces 8 with 31 and reports the
previous top. Four cells cover the full stack and the caller's saved word
during the exchange.

The [Lean laws](../Proofs/Stack.lean) relate the saved word to the
public `items` sequence. They prove that a pop after a successful push
returns the word just pushed and restores the original items.

```sh
"$v" check examples/lib/stack-replace.vlib
"$v" check examples/stack.v
"$v" portable examples/stack.v 42 14 2
```

The linked pool delivers `[4,31]` and `[8]` in 35 steps and two frames
with any allowance of at least four cells. The portable estimate covers
admission under replacement. See the [contract derivation](../docs/Postconditions.md#reusing-a-slot)
and [provider and value tests](../tests/stack.py).

## Append streams

Here `n` bounds the reader lengths. The [stream contract](../docs/Stream.md)
prices one pass. Successful appends run two passes and pay for reservation.
If the planned output exceeds `upto` or the reservation fails, the
destination keeps its previous contents and capacity.

| Module | Operation | Pass steps | Maximum appended words |
| --- | --- | --- | --- |
| [framing](framing.vlib) | `stuffFrame` doubles zeros, appends `0,1` and returns the payload length | `10n+9` | `2n+2` |
| [gather](gather.vlib) | `gather` appends the words at valid indices in request order and returns the miss count | `8n+5` | `n` |
| [merge](merge.vlib) | `mergeSorted` merges two ascending readers, choosing the left on ties | `14n+1` | `2n` |

The checker proves the declared resource and owner contracts. The
[library tests](../tests/library.py) check prices and concrete data.
The [merge proof](../Proofs/Merge.lean) identifies the words emitted in
one pass with Lean's `List.merge`. It covers arbitrary input lengths
and proves the result is sorted when both inputs are sorted. See
[V libraries in Lean](../docs/Lean.md) for the distinction between
data laws and ordinary replacement checks.
