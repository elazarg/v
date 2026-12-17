# Streams

A stream reads immutable arrays, emits words to one destination and optionally
returns a word. The declaration describes **one pure pass**. Its result depends
only on the reader snapshots and the word arguments. The caller can count the
planned words, reserve storage and repeat the pass on the same inputs.

```text
stream stuffFrame(mut array dst, array payload) returns word steps infer {
  let raw = 0;
  for x in payload {
    set raw = raw + 1;
    if x == 0 { emit dst 0; }
    emit dst x;
  }
  emit dst 0;
  emit dst 1;
  return raw;
}
```

Given `[42, 0, 7]`, the stream emits `[42, 0, 0, 7, 0, 1]` and returns
`3`. The empty input emits only `[0, 1]`. See `examples/framing.v` for
the same declaration using a named state record and a pool call.

## Writing a stream

The signature takes one `mut array` first, then any `array` readers, then
any `word` parameters. Omit `returns word` for a stream with no result.
Use `steps infer` in either case. Only a stream promising a word ends in a
`return expression;` at the top level. `steps at_most P` checks a ceiling
on one pass. To [publish stable prices](Modules.md#publishing-a-price)
for both work and output count, write `budget steps P width W`.
For example, the framing stream above fits `budget steps 12*n + 10 width 2*n + 2`.
The caller's `upto` still limits the requested output allocation.

- `let sum = seed;` introduces mutable local state. A record such as
  `state acc { sum = seed; count = 0; }` groups several words. Use
  `set acc.sum = acc.sum + x;` to update a field.
- `emit dst expression;` appends one word. Readers and parameters are
  immutable. The destination cannot appear in an expression or scan.
- Expressions use the shared unsigned 32-bit scalar language, including
  previously defined word helpers and `len(reader)`.
- `if condition { ... } else { ... }` takes the first branch on a nonzero
  word. The else block is optional. Both branches are checked.
- `for x in a { ... }` visits each word, in order. Consecutive scans
  concatenate results. Nested scans restart each inner reader.
- `for x in a, y in b { emit dst x + y; }` zips to the shorter length.
- `for x in a, y in b prefer x <= y as item { emit dst item; }` merges
  by comparing the two heads. Nonzero picks the left. Once a reader is
  exhausted, the other supplies the remaining words. The head names are
  visible only in the comparison. See `examples/merge.v`.
- `if index x = i in table { emit dst x; } else { set misses = misses + 1; }`
  binds the word at the zero-based index in the success branch. An invalid
  index follows the else branch. See `examples/gather.v`.

New bindings last until the end of their block. Active bindings cannot be
shadowed. The parser allows 64 parameters after the destination, 16 block
levels including the stream body, 256 statements per block and 64 fields per
record. Loops take their iteration counts from reader lengths.

## Reading prices

Let `n` bound every reader length. A sequence adds bounds and a branch
takes their maximum after charging its test. A scan costs one step to open.
Each visit adds one step for a single reader, two for a zip, or two plus
the comparison expression for a merge. At most `n` visits occur in a scan
or zip and at most `2*n` in a merge. Nested scans multiply visit bounds.

A local write, return or emission costs the expression price plus one.
A register equality or inequality with a literal takes one step. Other
conditionals add one to the expression price. A checked lookup
adds two. An emission contributes one to the width. All other primitives
contribute zero.

| Example | One pass, steps | Emitted words |
| --- | ---: | ---: |
| `stuffFrame` | `10*n + 9` | `2*n + 2` |
| `mergeSorted` | `14*n + 1` | `2*n` |
| `gather` | `8*n + 5` | `n` |

For framing, every visit costs at most 10 steps. Advancing costs 1, updating
the count costs 4, comparing against zero costs 1 including the branch, and
two emissions cost 4. Initialization, opening the scan, the two final words
and the return account for the remaining 9 steps.

## What Lean checks

`V/Stream/Model.lean` lowers control to `Prog` with typed stream actions and
tests. `V/Stream/Sound.lean` proves `Func.bounded` for the actual emitted
list and `Func.work_bounded` for the demand of the selected execution path.
Both results hold whenever each reader has length at most `n`. The price
and width are monotone. `Formula.simplify_eval` proves that the simplification
used for display preserves the numeric value.

These are abstract V charges. The reference pass materializes a Lean list,
and its interpreter uses list lookups for word slots and reader indexing.
Its host runtime and memory are outside this model. Reservation, refusal
and the cost of running both passes belong to the caller.

## Delivery through a pool call

`V/Delivery.lean` checks the result of the full `V.Named.stream` command.
Let `w` be the actual planned length, `limit` the call's `upto` value and
`space` the free cells at entry. The call takes its delivery arm exactly
when all three conditions hold.

1. `w ≤ limit`.
2. `w < 2^32`, so the width round-trips through a word.
3. `b.required w ≤ space` for the original destination `b`.

The last threshold is zero when the append fits the existing backing block.
Otherwise it is the larger of the final length and double the old capacity.
The replacement must fit before the old block can be released.

`stream_delivery` proves that success returns the planned result word and
appends the planned list after the original data, in order. A rejection
by the planner or a failed reservation leaves the original destination
including its capacity intact. Both paths preserve the surrounding values.
These guarantees concern the result before either continuation runs. The
caller must separately fund the demand to admit execution.

`stream_progress_iff` gives the exact criterion above. For a guarantee
independent of contents, `stream_progress` substitutes the published width
at a bound on reader lengths. For example, when framing three words into an
empty destination, a limit of 8 and eight free cells guarantee delivery.
The payload `[42, 0, 7]` itself requires only six.

Run the stream tests from the repository root with

```sh
lake build V.Stream V.Delivery
lake env lean --run tests/Stream.lean
```
