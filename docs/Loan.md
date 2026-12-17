# Fixed-length loans

A kernel can edit one initialized array, inspect any number of readers and
return an optional word. The pool keeps the target's length, capacity and
credits. Readers may alias each other. The pool removes the target from
scope while resolving readers, so it cannot alias a reader.

```v
fn encode(mut array buf, word previous) steps at_most 9*n + 1 {
  for sample in buf {
    set sample = sample - previous;
    set previous = previous + sample;
  }
}

pool {
  array a;
  push a 11;
  push a 15;
  call encode(a, 8);
  drop a; // [3, 4]
}
```

From the repository root, try these after `lake build`.

```sh
.lake/build/bin/v price examples/codec.v encode 4
.lake/build/bin/v trace examples/selection-sort.v 1000000 4096 5
.lake/build/bin/v trace examples/distance.v 1000000 4096 5
.lake/build/bin/v trace examples/heap.v 1000000 4096 5
.lake/build/bin/v trace examples/forest.v 1000000 4096 5
```

## Writing a kernel

The first parameter is `mut array a`. Follow it with any `array reader`
parameters, then `word x` parameters. Use `returns word` for a result and
`call f(a, reader, x) into result;` to assign it to an existing word.
Arguments and locals use the same wrapping 32-bit expressions as word
helpers. Array lengths in word expressions are converted to 32-bit words.
Loop counts and price calculations use natural numbers.

| Source | Behavior |
| --- | --- |
| `let x = e;` and `set x = e;` | Declare and assign local words. A word parameter is a local copy. |
| `state t { first = 0; last = 0; }` | Group word locals under names such as `t.first` and `t.last`. |
| `if e { … } else { … }` | Choose the first arm for a nonzero word. The else arm is optional. |
| `if index i = e in a { … }` | Bind an immutable word index inside the success arm when it is below the initialized length of `a`. |
| `load a[i] into x;` | Read through an index checked for this array. |
| `store a[i] e;` and `swap a[i] a[j];` | Write only to the mutable target. Literal zero is also valid when the array is known nonempty. |
| `for x in a { … }` | Visit each word. On the target, write the edited word back even on early exit. Other accesses to the target are hidden during this visit. Reader elements are immutable. |
| `for x in reverse a limit count { … }` | Visit the last words first and stop after at most `count` visits. The limit expression is evaluated once at entry. Both modifiers are optional. |
| `for i in 0 .. len(a) { … }` | Visit checked positions in ascending order. |
| `for end in reverse 1 .. len(a) { … }` | Visit positions from the last to 1 inclusive. |
| `repeat 32 { … }`, `repeat len(a) { … }` and `repeat bits(len(a)) { … }` | Iterate up to the indicated limit. A fixed count can be any unsigned word literal. |
| `break;`, `next;`, `return e;` | Exit the nearest loop, skip to its next iteration or exit the current kernel. A procedure uses `return;`. |
| `call f(a[0 .. end]);` | Lend the prefix strictly before the checked index `end` to an earlier kernel. |

A call expands the earlier body in a fresh scope. It restores the caller's
locals, loop cursor, readers and visible endpoint on exit. The edited words
and an optional result cross this boundary. Recursive calls, allocation,
resizing and borrowing a reader for writing are unavailable in a kernel.

### Grouped positions and binary search

`for i in 0 .. len(a) / 3` visits complete triples, leaving a trailing
one or two words alone. Positions such as `a[3*i+2]` use exact natural
arithmetic. Given a positive group width `w`, the checker accepts
`stride*i + offset` when the nonnegative stride is at most `w` and the
offset is less than `w`. The same guarantee applies to a reflection
`len(a) - 1 - position`. Use an explicit index test for other arithmetic.

`partition item in a while item < key into position;` writes the length
of the prefix satisfying the predicate. The predicate must be true on a
prefix and false thereafter. On an unsorted input the price still holds,
but there is no guarantee of finding the first mismatch. A query takes
two setup and result steps plus one midpoint probe and the predicate price
per iteration. Its budget is `bits(n)` probes. The result saturates at the
largest unsigned word.

### Heap walks

`ascend i in a` starts at the last leaf. `descend i in a` starts at the root.
A bare `if index j = e` inside a walk checks both bounds and the parent or
child relation using natural numbers. This rejects wrapped indices that
would otherwise be valid words. Only a checked edge can feed `next j;`.
A walk stops at a break, return or fallthrough without a successor. Its
fuel is the bit length of the array length, with zero visits on empty input.

The heap example keeps four sentinel words in each target before scanning
the samples. A zero-filled min-heap retains the largest four words. A
maximum-word-filled max-heap retains the smallest four. The final sort
loans shorter prefixes, leaving the already sorted suffix alone. If there
are fewer than four samples, unused sentinel words remain in the target.

### Disjoint sets

`examples/forest.v` runs five kernels over one fixed array. A root stores
the high bit plus its component size minus one. Other words are parent
indices. The example links eight singleton vertices by size, compresses
the path from 7 to 0 and checks connectivity before and after a merge.
Each find uses two loops of at most `bits(len(forest))` visits. The inferred price for find is `28*bits(n) + 17`. It also fits the
original `29*bits(n) + 19` ceiling at every length.

## Prices and guarantees

`steps infer` computes a formula in `n`, the maximum initialized length of
the kernel arguments. `bits(n)` is zero at zero and otherwise
`floor(log2(n)) + 1`. Straight-line prices add, a branch adds its test and
the larger arm, and each loop pays one setup plus its optional limit
expression, then one tick and the body bound per visit. When an arm
exits early, lowering puts the following work only in the continuing arm.
If moving a continuation would extend a temporary index over a new
declaration of the same name, that block keeps the continuation outside
the index test and may get a larger estimate.
A scalar expression pays the price of its syntax tree and
any resolved helpers. Assignments, stores, general tests and word
returns add one. Equality or inequality between a register and a literal
takes a single step, as in word helpers. Checked indices keep their
address and test charges.
A load, break or next costs one and a swap costs three. A derived address
adds one for a non-unit stride, one for a nonzero offset and two for a
reflection. An inlined kernel
pays its word arguments, one step and its body. This gives the following
body prices, before argument evaluation and the pool's dispatch and frame.

| Example | Kernel | Inferred body steps |
| --- | --- | --- |
| `codec.v` | `encode` | `9*n + 1` |
| `codec.v` | `decode` | `7*n + 1` |
| `selection-sort.v` | `selectionSort` | `(28*n + 15)*n + 11` |
| `distance.v` | `editDistance` | `6*n + 10*n + (29*n + 30)*n + 47` |
| `heap.v` | `leaf_path_sum` | `13*bits(n) + 7` |
| `forest.v` | `forest_find` | `28*bits(n) + 17` |

Concrete execution pays the selected path. The core loop uses the common
maximum length for scans, its bit length for walks and a literal count
for fixed repeats. Every probe pays a tick, including the unused
iterations after an early exit or beyond a shorter input. Only live visits
run the body. These are abstract machine steps. Host interpreter data
structures, running time and memory are outside the resource model.

`steps at_most` checks a sum of products of natural constants, `n` and
`bits(n)`, with parentheses. It leaves the inferred price available to
clients. For example, `9*n` fails on encode at zero, and `9*n+1` passes.
Use [`budget steps P`](Modules.md#publishing-a-price) to publish P itself.
A loan calling an earlier definition uses its published price even
when the compiler expands the callee's body. The expanded
body retains an independent checked estimate for execution.
The checker first compares matching syntax, allowing smaller constants
and either pairing of the arms of a maximum. This also applies to stream
and procedure replacement. If that comparison fails, it tries shifts 0,
1, 2, 4 and 8. For a shift `k`, it checks each length below `k` and
then compares coefficients in `n-k` and `bits(n)`. It uses a conservative
coefficient envelope for branch maxima on the left and a single
deterministically ordered arm on the right. Some true inequalities remain
unproved. A failed comparison carries a small counterexample when one is
found.

Source ceilings and each attempted polynomial comparison have a work
limit of 131,072 units. For two sparse polynomials of lengths `m` and `n`,
merging costs `m+n+m*n` units, multiplication costs `m*n*(m*n+1)`,
and final coefficient comparison costs `m*n`. The checker deducts this
allowance before each operation. A ceiling that exceeds it is rejected
during parsing. A comparison that exceeds it cannot establish conformance.
This is a conservative guard on polynomial expansion. It does not model
the running time of the compiler or change any program's step charge.

### What Lean checks

* `Loan.Block.quote` identifies the symbolic price with the core
  `Prog.quote` for every length. `Loan.Func.sound` uses `Prog.quote_sound`
  to bound the selected run. `Loan.Func.mono` proves price monotonicity.
* `Loan.Func.length` follows from the fixed vector length of every target.
  `Loan.Block.isolated` proves reader preservation and that positions at
  or beyond the current endpoint cannot change, including in nested calls.
* `Loan.Block.follow_run` proves the early-exit rewrite preserves exact
  results and resource use. `Loan.Block.follow_le` proves its symbolic
  estimate never increases.
* `Loan.Func.index_safe` proves the core execution has no out-of-range
  accesses for any inputs. The `Loan.badAccess` observer covers loads,
  stores, swaps, element visits and writebacks, prefix loans and partition
  probes. A group index supplies the premise for `Loan.Affine.in_bounds`.
  `Loan.Block.partition_spec` separately proves the query returns the
  boundary under the prefix condition.
* `Loan.fits_sound` turns a successful price comparison into an inequality
  at every natural length. Price conformance alone says nothing about
  agreement on the words returned by two providers.

The parser checks scope and call signatures. A second pass,
`Loan.Block.indexOK`, rechecks positional bindings on the fully lowered
program, including every inlined body. It checks the input and group
width, protects the binding against reassignment, and releases it at
scope exit. For a zero position it requires evidence of a nonempty input.
A `Loan.Func` requires this certificate even when constructed directly
in Lean. A raw `Loan.Block` can still be built and interpreted without
it. The theorems concern the elaborated program. The algorithm outputs of the
source examples are tested. The separate `V.Codec` model has a proved
round trip. The source codec is checked against that model on small arrays.

```sh
lake env lean --run tests/Loan.lean
python3 -B tests/loan_review.py
# Optional comparison with the historical checker
bash tests/compare_legacy.sh
```

The randomized test writes its pools to a temporary directory. It compares
the dropped arrays and returned words with both the legacy interpreter and
independent Python computations. It also probes malformed loans and
insufficient price declarations.

### Legacy source compatibility

`tests/loan_compat.py` checks the unmodified libraries under
`examples/library` in the archived checker with at least one top-level mutable array function.
It also isolates each function with its local or directly imported helpers,
leaving unrelated ownership and pool declarations out. Both passes use
`v check`. This study measures elaboration only.

Of 44 mixed libraries, 17 pass unchanged. The corpus contains 106 mutable
array functions. Calls that resize storage account for 23 and stream or
commit operations for another 8, counting transitive calls. All 75
remaining fixed-length candidates check with their original annotations.
64 request inference. The 11 with explicit ceilings include the COBS
decoder, galloping search and three functions depending on forest find.
Pass `--library DIR --verbose` to the probe to inspect each result.
