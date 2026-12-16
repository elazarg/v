# Structural V programs

For named procedures, imports and expressions, see [named programs](Pool.md).

Run these commands from the repository root.

```sh
lake build
.lake/build/bin/v check examples/saved.v
.lake/build/bin/v run examples/saved.v 9 4 1
.lake/build/bin/v run examples/saved.v 7 2 1
```

The three arguments to `run` are available steps, total cells and call frames.
The program below carries a saved word alongside a reservation. It has the same
shape as [the example](../examples/saved.v).

```text
fn commit(((pending | buffer), saved)) {
  dist;
  match {
    left  { fillSaved; }
    right { second { release; } ununit; }
  }
}

fn main() {
  new;
  unit;
  second { save 7; }
  first { reserve 2; }
  call commit;
  drop;
}
```

The empty buffer header and the saved word occupy two cells. With four cells,
the reservation can obtain two more. The left arm fills both slots with 7 and
consumes the saved word. At two cells, the reservation returns the original
buffer. The right arm releases the saved word. Both arms return one buffer,
which `main` drops. Skipping `release;` would leave `(buffer, saved)` where
`ununit;` requires `(buffer, unit)`. The checker catches this even if the
chosen budget would always take the other arm.

## Choosing a check

- `v check FILE [STEPS CELLS FRAMES]` infers a sufficient budget over both arms
  of every match. Supply all three numbers to test a proposed budget.
- `v verify FILE STEPS MIN_CELLS FRAMES [FIRST_PREFIX_CSV]` checks that every
  pool at or above the given minimum funds the whole program. With a prefix
  such as `41,52` the first dropped buffer must begin with those words.
  Use `-` to require a drop with any contents. Omitting the prefix checks
  funding alone.
- `v run FILE STEPS CELLS FRAMES` follows the execution selected by that budget.
  A charged refusal is a normal outcome. Insufficient funding for a mandatory
  operation rejects the run. The CLI reports the total requirement
  when available. A helper can fail earlier on its remaining allowance.
- `v trace FILE STEPS CELLS FRAMES` also lists the reservations, their
  shortfalls and the data in every buffer at drop. The trace is shown only
  after the whole program has been admitted.

| Example | Sufficient steps, cells, frames | Concrete steps, cells, frames | Work |
|---|---|---|---|
| [Saved word](../examples/saved.v) | 9, 4, 1 | 7, 2, 1 | 7 |
| [A thousand pushes](../examples/grow.v) | 4,002, 3,001, 0 | 2,036, 1,537, 0 | 2,036 |
| [Reservation with retry](../examples/retry.v) | 46, 34, 1 | 19, 4, 1 | 16 |
| [Ticket booking](../examples/booking.v) | 52, 17, 3 | 34, 4, 3 | 34 |
| [Direct sample log](../examples/sample-log-direct.v) | 37, 21, 2 | 26, 9, 2 | 26 |
| [Buffered sample log](../examples/sample-log-buffered.v) | 45, 22, 2 | 33, 7, 2 | 33 |

A smaller budget can fund a particular path. A grant can also exceed the work
because a request has to be funded before a refund becomes available. The
uniform checker can lose precision when it combines the largest costs on
separate paths. The tighter booking proof in [Booking.lean](../V/Booking.lean)
uses the spare capacity after releasing a ticket. For repeated pushes, the
checker charges at most four steps and three cells per push, plus setup and
cleanup. Its potential argument pays for copying at a later resize.

The two sample log files share an identical client. At nine cells the direct
version appends four words immediately. Holding one extra cell in the buffered
version forces a retry with a single word. Ten cells suffice for appending all
four in either implementation. The tests compare the command-line costs with
the Lean example at each boundary. The independent proof of delivered data
applies to the [Lean programs](../V/SampleLog.lean).

## Verifying a range of budgets

```sh
.lake/build/bin/v verify examples/sample-log-buffered.v 33 7 2 41,52
```

```text
verified steps=33 cells>=7 frames=2 stable_from=10 first_prefix=[41,52]
```

At seven cells, the first request is short by three. Every allocation
decision stays the same at eight and nine. At ten the first request succeeds,
and every larger pool follows that same path. The field `stable_from` gives
the first pool the checker examined with no refused reservation. Charges,
output words and the sequence of events are fixed from there on.

With several refusals, `verify` uses the smallest shortfall to decide
where to check again. A definite failure names the smallest violating
pool. If 4,096 jumps still leave a refusal, the checker reports an
inconclusive result. The [proof](../V/Verify.lean) covers all larger pools
whenever the command succeeds, regardless of how many jumps it took.

## How to read the source

Each command consumes the current value and passes one value to the next
command. An empty block is the identity. `fn name(T) { ... }` declares the
input type and the compiler infers the output. `fn main() { ... }` starts and
ends at `unit`. Parentheses around a pair or sum are part of the type, so
`fn f((buffer, saved))` takes one product. Names use letters, digits and
underscores and cannot begin with a digit. Use `//` for line comments. All
numbers are unsigned decimal literals with at most ten digits, through
4294967295.

| Form | Input | Output and effect |
|---|---|---|
| `new;` | `unit` | An empty `buffer` with one header cell |
| `push x;` | `buffer` | Append one word, paying for any mandatory resize |
| `trim;` | `buffer` | Remove the last word if present and retain capacity |
| `drop;` | `buffer` | `unit` after freeing its cells |
| `reserve n;` | `buffer` | `(pending \| buffer)` with the original buffer on refusal |
| `fill x;` | `pending` | `buffer` with the reserved slots filled with `x` |
| `cancel;` | `pending` | `buffer` with the original words, retaining the acquired capacity |
| `save x;` | `unit` | A `saved` word in one cell |
| `release;` | `saved` | `unit` after freeing its cell |
| `fillSaved;` | `(pending, saved)` | Fill with the saved word and release its cell, returning a `buffer` |
| `loanGate n;` | `buffer` | Same buffer, requiring and returning `n` steps plus the length if full |
| `testLen n;` | `buffer` | `(buffer \| buffer)` selecting the left arm for length `n` |
| `call name;` | Earlier function's input | Function's output, paying one dispatch and one frame |
| `repeat n { ... }` | `A` | Apply a block from `A` to `A` exactly `n` times |
| `tick n;` | `A` | Preserve the input and charge `n` explicit steps |

### Products and alternatives

A product carries both its components. `first { ... }` and `second { ... }`
operate on the named side and preserve the other one, including its held
credits. `unit;` appends an empty right component. `ununit;` removes an empty
right component. `swap;` exchanges sides and `assoc;` changes
`((A, B), C)` to `(A, (B, C))`.

A sum carries one of two alternatives. Given an `A`, `left B;` creates the
left alternative of `(A | B)`. Given a `B`, `right A;` creates the right
alternative. Write `match { left { ... } right { ... } }` to handle both cases.
The two arms must return the same type. `dist;` turns `((A | B), C)` into
`((A, C) | (B, C))`, so the selected arm receives the sibling exactly once.

Structural commands, match selection and loop control carry zero implicit
steps. The primitive test, dispatch and each executed body still have their
own prices. The explicit ticks in the booking port account for the earlier
language's matches and wrappers.

## Scope and limits

The structural syntax describes closed storage programs with literal
values and widths. Both frontends use the same typed storage core. `Source.check` parses
and elaborates into a typed block. [Source.check_sound](../V/Source.lean) starts at successful
elaboration. It proves that funding the static quote admits every gate in the
concrete execution, restores all cells and frames and accounts for all steps.
The parser has no separate source-semantics proof.

For predictable processing, the compiler accepts at most 65,536 bytes, 128
functions, 256 statements per block, 32 levels of block and type nesting,
and 256 nodes per context type. Per function it counts at most 2,048 expanded
operations and 4,096 requested words across pushes and reservations. It
counts calls by body size and includes both arms. Each loop counts its body
and one control operation per visit, with at least one body counted for
checking. These are implementation limits. They do not change V charges.

Run `python3 -B tests/source.py` after building to replay both sides of the
budget boundaries, incorrect ownership and source size limits.
