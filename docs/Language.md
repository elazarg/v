# V 0.1 language reference

The checked library language consists of word functions, array functions, owning functions and finite pool programs. A library can edit arrays, return owners and unfinished work, and publish bounds a client can use at a call. The bounds measure steps, live cells and call depth on V's abstract machine. Word functions can also publish a checked upper bound on the result. A resource contract alone leaves the meaning of the returned data to the library. Document and test data semantics such as ordering, rollback and which records are kept.

## Files and checking

Source numerals use decimal or `0x` followed by hexadecimal digits. Write a separator between a numeral and a name. Command-line counts use decimal digits only. Both forms allow up to 4,096 digits. Word values must also fit in 32 bits. Comments starting with `//` end at LF, CR or CRLF. The checker limits delimiter nesting, import depth and each arithmetic operator chain to 1,024. These limits apply to source structure independently of step budgets.

A `.vlib` file contains imports, an optional export list and library declarations. A pool in a `.v` file puts those same imports and declarations inside `pool steps K cells C slots S frames F { ... }`, before any operations. The library declarations are `fn` for words or arrays, `contract fn`, `own fn`, `linear` and `exits`. Use `use "path.vlib";` with a path relative to the importing file. Imports bring public names into scope without qualification. The loader resolves a canonical file once, rejects import cycles and checks each library against its own imports.

```v
use "booking.vlib";
export Room, prepare;
```

The [preparation library](../examples/library/prepare.vlib) can call `order` from its dependency. A client importing just this file can use `Room` and `prepare`. Without an export list a library publishes all its local and imported public names, as before.

- Write at most one nonempty list in a library, after imports and before declarations. It can select imported names for re-export. Unknown, repeated or ambiguous names are errors.
- A type and a function have separate namespaces. Each visible name must be unique within its namespace in one scope. Two libraries can each use a private helper called `install`. Importing the same definition along two paths shares it.
- Export every named type used in an exported function signature or a public `exits` payload, including types nested in products. An exported `linear` type keeps its constructors private. Types used only inside those constructors can remain unexported. The defining library still has to resolve and check them.
- The checker verifies private definitions too. An independent direct import of the provider still makes its public declarations available. See [module boundaries](Modularity.md#choosing-a-boundary-when-a-representation-changes).

Types, word functions, array helpers (including stream contracts) and owning functions each resolve dependencies in declaration order. The linker processes types and array helpers before owning bodies, so an owning function can borrow a helper declared below it. Array functions cannot call owning functions. The call graph is acyclic. Names begin with a letter or underscore and can then include digits. Numbers are decimal and `//` starts a line comment.

| Stage | What it checks |
| --- | --- |
| Parse and link | Syntax, import visibility, declarations and call sites. Even in skipped pool blocks, calls must name a known function, pass the correct arity and literal word ranges, respect aliasing and use the correct owner pattern or result delivery form. |
| Check a definition | All functions, including unused ones, and all arms of a library body. Word and owner scopes, bounded traversal, array access and the advertised resource clauses must have proofs. |
| Preflight a closed pool | The selected path must have live handles of the required types, fresh destinations, valid word conversions and enough liquid credits, cells and frames for its operations. Preflight computes concrete values and exits while accounting conservatively for charges at public boundaries. Skipped pool blocks need no live handles or funding. |
| Run an admitted pool | Execute the selected operations and report actual work, refunds, occupied cells and held credits. Return owners and settle each loan before starting its continuation. |

Use `v check library.vlib` to see inferred prices and verified promises. Use `v check client.v` to check a closed pool and `v trace client.v` to see its ledger. The guide covers building the executable and [quoting individual array calls](Guide.md#quote-a-call-before-executing-it).

## Words, addresses and lengths

| Context | Values, expressions and lifetime |
| --- | --- |
| Array function | A `word` is an unsigned 32-bit value. Each arithmetic operation wraps modulo 2³². Division rounds down, with `x / 0` equal to zero and `x % 0` equal to `x`. Comparisons `==`, `!=`, `<`, `<=`, `>` and `>=` yield zero or one. For example, `set changed = before != after;` stores a flag. `select(test, yes, no)` selects on a nonzero test and charges for all operands. Word parameters are private mutable copies. `let x = expr;` and `state s { x = expr; }` at function entry add mutable frame words. Initializers can read earlier words. Refer to a field as `s.x`. |
| Owning function | Word parameters and locals are immutable. `word distance = current - previous;` and `if distance > 1 { ... } else { ... }` use the same word operators as array functions. A nonzero test takes the first arm. Lengths, minima and positive literal quotients can also form exact counts. Use `min(limit, len(first.second) / 2)` to bound a count before using it as a word. Calls, loans and edits take expressions. Each computed operand costs the same as binding it to a fresh local immediately before the instruction. |
| Pool | `word k = expr;` allocates one cell. `set k = expr;` reuses it and `drop k;` frees it. Words use the shared operators. Exact counts can include `len(handle)`. The pool checks each conversion to a word on the selected path. In a call use `word k + 1` to pass a computed value without consuming the cell. Literal call operands must fit in a word at link time. |
| Array address | Checked positions are scoped to the successful check or traversal. In `if index i = offset in a`, `offset` is a word expression and can wrap before the range check. Counted and tree traversal addresses use checked natural arithmetic over cursors and lengths. The checker proves safety in the initialized prefix. An index binder cannot be used as a word or escape its scope. |

[Scalar expressions](Ownership.md#scalar-expressions) support `+`, `-`, `*`, `/`, `%`, unsigned comparisons, `min` and `select`. An owning local uses the current frame and needs no array loan or pool cell. A pool binding occupies one cell. Passing a pool expression directly needs no temporary cell.

Length counts initialized words. Capacity includes unused slots, which cannot be read. An array uses one header cell plus its capacity. A full array may need room for a whole replacement block while the old block is still live. Removing initialized words leaves capacity allocated.

## Word functions

A library can give arithmetic a name and a checked price. This complete program uses one word cell, no array and no call frame.

```v
pool steps 9 cells 1 slots 0 frames 0 {
  fn double(word x) returns word steps at_most 4 {
    return x + x;
  }

  draw 9;
  word result = double(20 + 1);
  drop result;
}
```

The argument costs three steps. The body reads `x` twice, adds once and returns once. Binding and dropping the result cost one each. The total is nine. Passing an argument evaluates it once even if the function ignores it. All arguments must fit a word. In an owning function, bound an exact count before passing it, for example `double(min(len(self), 100))`.

- Declare zero or more `word` parameters, a `returns word` result and either `steps infer` or `steps at_most K` for a natural literal `K`. Start with any `let` or `state` declarations. The body can assign local words, branch, repeat and return. Every path must return a word. Initializers see parameters, earlier local words and earlier or imported word functions. Each binding pays for its expression and one assignment. Use `set` to update a local or a state member. Word parameters in a pure helper are read-only. See [saturating addition](../examples/library/counters.vlib). The names `min`, `select` and `len` are reserved for built-ins in this position.
- Use `f(expr)` anywhere a library or pool accepts a word expression. An argument in a pool call still needs the `word` marker. Resource formulas, natural cursor addresses and register programs have separate expression grammars.
- Word calls always inline with a private binding for each argument. The price is the sum of argument costs and the checked body cost, including its return. A loose cap validates the definition. Callers reserve its inferred price. There is no extra dispatch tick, frame or pool allocation. An owning caller can use a published result bound when planning a reservation.
- The [temperature example](../examples/library/temperature-offset.vlib) uses one helper in an array scan, an owning edit and a [pool](../examples/library/temperature-offset.v). Run `v price examples/library/temperature-offset.vlib offsetTemperature auto 4 0` to check its body price and additional frames.

### Bounded word loops and result promises

[Score a decimal identifier](../examples/word-core/score.vlib) with `repeat 10 { ... }`. Each visit can update local words, evaluate word calls, branch and run nested repeats. Falling through or using `next;` starts the next visit. A `break;` leaves the innermost repeat with all edits intact. Return after the loop. The limit must be a natural literal, including zero. All bodies are checked even when unreachable.

Setup costs two ticks. Each visit pays for its expressions and assignments, one tick after each branch test and one for the visit decision, including a break. The checker reserves the maximum visit price times the limit plus setup. It charges only executed work.

Add `ensures result <= N` after the step clause to publish an inclusive word bound. The checker combines literal values, comparisons (at most one), minima and published call bounds. It takes the larger bound across alternatives. Sums and products use their natural bounds capped at 4294967295. Division and remainder preserve the dividend's upper bound. Subtraction and reads of parameters or mutable locals use the full word range. No range is inferred from a branch condition. A true claim can fail if it needs a loop invariant or reasoning about how two operands are related.

In this example, `score` clamps its final total to 15. The two calls in `pairScore` therefore establish a bound of 30. Removing the promise from `score` leaves the implementation unchanged but prevents the caller from proving 30. A [replacement](Modularity.md) must publish an equal or tighter bound. The guarantee allows different results within the range.

To specify **which word** the function returns, add `ensures result == expression`. For example, `ensures result == select(x, x - 1, 0)` requires saturating subtraction. Ordinary subtraction wraps to 4294967295 at zero. A function may publish one exact formula and one upper bound in either order. V checks each independently. The upper bound still controls range-based pricing.

Use entry parameters, word literals, arithmetic, comparisons, `min` and `select` in the formula. The usual word semantics apply, including wraparound. A formula cannot refer to locals, lengths or other functions. A body may call earlier helpers. To prove an exact result, V substitutes each helper’s published formula at the call site. A missing formula can prevent the proof even if the call's result is later discarded. Contracts add no runtime steps.

The [loop in advance](../examples/exact-words/reference.vlib) illustrates the proof rule. Adding a stride three times gives the same word as [multiplying it by three](../examples/exact-words/compact.vlib), for all initial values. V compares sparse polynomials modulo 2³², including `x * (x + 1) == x * x + x`. A monomial keeps repeated factors. Coefficients wrap and zero coefficients disappear. The checker can also commute `min` operands, simplify division by one and recognize unsigned zero tests. It limits each sum or difference to 1,024 incoming terms and each product to 1,024 term pairs before collecting coefficients. An inconclusive comparison rejects the proof. Equal functions can still have different coefficients. For example, `2147483648*x*(x-1)` is always zero because one of two consecutive integers is even. The [forward checker](../V/WordForward.lean) follows both arms, merges the current local values and checks the suffix once. It recognizes complementary guards, reflexive comparisons, division by zero and remainder by zero. It simplifies small polynomial expressions inside operators on both sides of a claim. For example, the unsigned range of a remainder lets it prove that both `x % 16 < 16` and `x % 16 <= 15` return one.

The 65,536-unit proof budget includes visits, expression checks and one unit per frame slot at each join. A frame includes arguments and locals. A branch without an early exit needs one join. A possible early exit can require a second join with the suffix. For example, 800 copies of `if x { set r0 = x; }` fit with one argument and 64 locals initialized from `x`. With 1,000 copies the slot checks and expression work exceed the budget. A separate traversal guard allows 4,096 nodes per expanded symbolic term. Either limit can reject a true formula. Functions without exact promises skip this analysis.

### Returning early from a word function

```v
pool steps 8 cells 1 slots 0 frames 0 {
  fn increment(word x) returns word steps at_most 5 {
    if x == 0 { return 0; }
    return x + 1;
  }

  draw 8;
  word sample = increment(0);
  drop sample;
}
```

A pure word branch comparing a slot directly with a literal costs one tick. Either operand order, an explicit `else` and a test inside a repeat use this same rule. Thus `t == 0` and `t < 1` cost the same. A comparison used as a value still computes a word. On zero, reading the literal and returning it cost two more. Otherwise the addition and return cost four more. A general test costs its expression plus one tick. Nested tests and `else` use the same continuation rules as an array visit. The checker rejects missing returns, unreachable statements and invalid operands even on a skipped arm. The expression `select(test, yes, no)` still evaluates both alternatives.

The caller reserves seven credits for the binding, including one each for argument evaluation and the binding itself. The zero path spends five. The drop needs one more guaranteed credit. Reducing the draw to seven fails even though the whole run would spend only six. The [replacement test](../tests/word_returns.py) swaps in `return 0 + 0;` on the first arm. It has the same ceiling and uses both saved credits.

**Where savings appear.** The [timed evaluator](../V/WordTime.lean) returns a value with the work spent and a proof that it fits the price. It follows nested pure calls, pool word bindings, assignments, tests, pushes and call arguments, and owning locals and tests. Single-array functions keep the saving through local initialization, nested call arguments, assignments and returns. Indexed edits also track work in offsets, tests and writes. An early return pays only for the path taken, including the return expression.

The caller reserves the whole price before a pool call. A [trace example](Resources.md#composing-array-functions) shows why the next operation can use some refunds immediately and others only appear at settlement. Array conditions, pushes into a reserved slot, stream assignments and emissions, and batch call arguments now use the work of the selected path. Frame initialization and cursor comparisons also track actual work. Cursor commit fields, partition predicates and some mixed word and count conversions can still charge the full bound.

### Count the evaluations

The [timer program](../examples/library/guarded-work.v) starts with `[0, 4]`. Two functions each copy the timers after one tick. A third replaces each original timer with a flag indicating whether it will still be running. Predict the copies `[0, 3]` and the flags `[0, 1]`. The zero case of `remaining` returns early so it saves two steps. Replacing `return 0;` with `return 0 + 0;` makes both paths cost five.

Four cells are live before each copy. The timers use three and the empty destination uses one. A stream plans the writes first. Growing from one slot to two temporarily needs three more cells while the old slot is live. A batch requests two slots at once, before visiting any timer. Each destination is dropped before the next operation.

| Pool cells | Stream | Batch | Evaluations on zero, including the flag test | Padded work | Work with early return |
| ---: | --- | --- | ---: | ---: | ---: |
| 5 | Plan, refuse | Refuse | 1 + 0 + 1 | 56 | 52 |
| 6 | Plan, refuse | Write | 1 + 1 + 1 | 76 | 70 |
| 7 | Plan, write | Write | 2 + 1 + 1 | 95 | 87 |

Inside a loop over a read-only input, combine `set`, `emit` and nested `if` with an optional `else`. Both arms are checked. A general guard costs its expression plus one control step per pass. The single guarded emit `if x == 0 { emit dst x; }` keeps its one-tick immediate guard. See [the parity filter and its receipt](Design.md#one-loop-from-source-to-receipt).

```sh
.lake/build/bin/v explore examples/library/guarded-work.v --cells 5,6,7
python3 -B tests/guarded_work.py
```

At seven cells the [trace](../examples/library/guarded-work.out) charges 35, 21 and 20 steps including dispatch. Setup and drops add 11. Both versions still require the same call allowances of 43, 23 and 22. The [test](../tests/guarded_work.py) also checks the first and later visits to a capped batch. Each visit pays for its arguments, even when the full arm ignores them.

**Move the helper into a local initializer.** A stream that plans emissions initializes once on refusal and twice on a successful copy. A guard that returns after inspecting the initialized local pays once and skips both scans. A batch or emitting cursor sets up its frame once, even if its reservation fails. An unguarded committing cursor checks the destination length first. A short prefix costs two steps and skips initialization and traversal.

**Count cursor comparisons.** Merge `[0, 2]` and `[0, 1]`, choosing the left head on ties. The [cursor test](../tests/cursor_work.py) ranks zero as zero and other words as their successor modulo 2³². The three comparisons see `(0, 0)`, `(2, 0)` and `(2, 1)`. Draining the last 2 needs no comparison. Each comparison reserves 13 steps for two argument reads, two five-step ranks and the comparison itself. The three zero arguments save six steps. With 14 steps for setup and emissions the call reserves **53** and spends **47**, excluding dispatch. A refused allocation spends just two. The test also checks a wrapped successor, where a zero result saves nothing.

```sh
python3 -B tests/cursor_work.py
```

The [indicator](Indicator.md) uses a guarded helper to decide when to send a command. The [replacement rule](Modularity.md#checking-a-replacement) lets different implementations take different paths under one upper bound.

## Array functions

`fn f(mut array a, array src, word x) returns word steps infer { ... }` lends `a` exclusively, lends any readers jointly and passes words by value. Omit readers for a single-array function and omit `returns word` for a void function. Readers may alias each other in a pool call. The mutable argument must have a different handle. Borrowed arrays and frame words cannot escape the call.

An ordinary `return;` or `return expr;` succeeds and keeps completed writes. A void function can also fall through. A word function must explicitly return a word on every successful path, including when a loop runs zero times. Allocation refusal returns the original array and no word. A committing cursor can also refuse on a short initialized prefix.

| Form | Supported composition |
| --- | --- |
| Single-array edit | Use element scans such as `for x in reverse a limit count { ... }`, nested checked edits, counted index loops, bounded `repeat` blocks, logarithmic `descend` and `ascend` traversals, or shrinking prefixes. A scan snapshots its visit limit at entry and can stop with an early return. An element loan excludes nested traversal or a second loan of the whole array. Use `partition` for binary search over a true prefix. The checker bounds the search. The library supplies any sortedness or monotonicity invariant. |
| Single-array call | A fixed-length helper can run between edits, inside a checked block or during an ordinary bounded visit. `call f(a, expr) into w;` writes a returned word to an existing slot after evaluating the arguments. `return call f(a, expr);` forwards a word. A growing helper can be forwarded at entry or used with `try call ... else return;` at entry followed by fixed-length work. A chain of read-only guards of the form `if expr { return ...; }` can precede these fallible operations. |
| Single append | `try reserve a else return;` at entry secures one `push a expr;` priced at the word expression cost. A possible refusal must precede writes. The checker admits one such reservation, possibly after read-only early-return guards. The successful continuation can edit the extended array. |
| Fixed edit with readers | Use locals, assignments, word tests, position checks, counted loops, bounded visits, fixed calls and returns. Read any declared input. Only the destination can change. It keeps its initialized length and capacity. The call cannot refuse. |
| Stream | A stream can scan readers to update private words and emit, or use a two-reader cursor with a preference expression and an optional final commit. A one-reader batch may call a void helper per visit or branch on a length limit and run a sequence of void helpers in each arm. At most one final fixed pass on the destination can follow the loop. It takes no word operands. Use `call finish(dst);` for a void pass or `return call finish(dst);` to forward its word. The full branch must preserve length. The batch reserves sufficient storage before editing. |

A single-array edit and its element scans support `if expr { ... } else { ... }`. Nonzero takes the first arm. The second arm defaults to empty. A return skips the remaining statements, including the rest of a scan. A branch inside a scan can update the current element and private words. Outside a scan, arms can also run fixed calls, position checks and loops. Each path may spend its reserved slot once. See the [counter library](../examples/library/counters.vlib).

A stream has its own planning rules. In a [batch length test](Resources.md#calling-different-helpers-below-and-at-a-limit), fixed edits can surround one growing helper below the limit. The full arm allows only fixed edits. Either arm can be empty. A two-reader commit writes specified fields into the initialized prefix, preserving the suffix. A guard may return successfully before a commit. See the [checked access and traversal rules](Resources.md#checking-one-position) and [stream forms and pricing](Resources.md#variable-length-output).

### Fixed edits with readers

[Gather](../examples/library/gather.vlib) reads an offset from one array, looks it up in another, then stores into an existing destination position. Try `v trace-index examples/library/gather.v`. The missing lookup leaves a zero in the third position. The call returns three successful writes.

- Each `if index i = expr in a` checks the initialized length of **that array**. Use `i` only with `a`, even when two lengths are equal or a pool supplies the same handle for both readers. A checked position survives a change to the word that supplied its offset.
- Use `repeat len(a)` or `repeat bits(len(a))` with any declared array. A nested visit may select another buffer and keep the outer positions. Terminate each visit with `next;` or `break;`. Return from the function outside the visit.
- Frame setup runs once, before any early return. Several consecutive `repeat` blocks can write to the same destination. Each sees earlier writes. To **change which array is writable**, return the loan to an [owning function](Ownership.md#fixed-loans-with-readers) and borrow again.
- A fixed edit can call a fixed single-array helper on the destination. The readers stay with the caller. Neither function can emit or resize. In the output of `v check`, `scratch 0` means the edit needs no temporary storage cells. The frame for local words is counted separately.
- The public size `n` counts the destination and every reader position. Repeated reader handles count once per occurrence. The [work bound](Resources.md#fixed-edits-with-readers) can be conservative.

### Checked blocks

A standalone `if index` can check another position before editing. This is the comparison used by the [three-word sorting network](../examples/library/network.vlib).

```v
fn compareExchange(mut array data, word left, word right) steps infer {
  let x = 0;
  let y = 0;
  if index i = left in data {
    if index j = right in data {
      load data[i] into x;
      load data[j] into y;
      if x > y { swap data[i] data[j]; }
    }
  }
}
```

Both positions must exist before either load runs. A missing `else` means an empty arm. Word conditions take the first arm on a nonzero result. Either arm can set words, use the addresses in scope or nest more checks. Assignments and array writes survive the join. Each new address expires when its successful arm ends. The block cannot resize the array or return from the caller.

Either arm can run a counted loop or an ordinary `repeat`. A successful check freezes the position for the entire arm, even if the loop overwrites the word that supplied the offset. The [guarded scan test](../tests/counted_paths.py) checks position one, searches for a nonzero value and writes it back to the saved position. A `break;` ends the search. The following repeat can still use the saved position. Once the loop ends, its cursor expires. Writing `break;` or `next;` in the standalone arm outside a loop is an error.

### Keeping a checked position across a call

A standalone `if index` and an ordinary `repeat` can call a fixed helper on the mutable destination. The helper must be an earlier single-array function. The checker requires it to finish with the same length and capacity, without refusal. This keeps every existing position valid. Values at those positions can change.

```v
if index shelf = bin in stock {
  call takeBoxes(stock, bin) into original;
  load stock[shelf] into remaining;
}
```

In [shipping](../examples/library/shipping.v), `bin` is a word and `shelf` is a checked position. The helper receives the word and checks its own position. Passing `shelf` as a word or writing the result into it is an error. A word result requires `into` and an existing word slot. A void call omits `into`. Arguments use the caller's values before the result write. An early return from the helper resumes the caller at the next statement.

This rule also works in nested bounded visits, and in fixed edits with readers. A caller that reserved a slot can still push after the call. An element loan inside `for x in a` still excludes borrowing the whole array. Counted loops accept fixed calls. Prefix edits and tree walks exclude ordinary array calls. Visits using `amortize` also check the helper’s cost and result slot. See the [worked comparison](Interactions.md#can-a-helper-perform-the-store).

### Counted visits

In `for i in 0 .. len(a) / d { ... }` the cursor advances in increasing order. The divisor defaults to one. Fallthrough and `next;` advance the cursor. A `break;` ends the innermost traversal and execution resumes just beyond it. The body accepts word branches, checked probes, fixed calls, other counted loops and ordinary bounded visits. A `repeat` still needs an explicit decision on every reachable path. The progress rule for `amortize` excludes nesting.

The [duplicate filter](../examples/library/suppress.vlib) saves a key in a word, clears all equal slots in a nested scan and restores the first slot using the outer cursor. A nested cursor cannot shadow that cursor or escape its loop. Each address expression uses at most one counted cursor, from the array being accessed. A successful word probe grants only its checked position. Index arithmetic and [group pricing](Resources.md#walking-an-array-by-index) use natural numbers.

### Bounded visits

A single-array function can choose its own next position. Here each word names a parent. A node that names itself is a root.

```v
fn reachesRoot(mut array links, word pos) returns word steps infer {
  let parent = 0;
  let found = 0;
  repeat len(links) {
    if index i = pos in links {
      load links[i] into parent;
    } else { break; }
    if parent == pos {
      set found = 1;
      break;
    }
    set pos = parent;
    next;
  }
  return found;
}
```

A missing parent takes the `else`. The loaded word survives the check, while `i` expires. A cycle consumes the visit limit. Both return zero. An empty buffer runs no visits. The [path compression library](../examples/library/links.vlib) uses a second pass to edit only paths that reach a root.

- `repeat 32`, `repeat len(a)` and `repeat bits(len(a))` fix a maximum number of visits on entry. Length is the initialized length. The bit length of zero is one in V.
- Arms can share the statements that follow a check. Each complete path ends in `break;` or `next;`. Either decision skips the rest of that visit. A break or exhausted count continues after the loop. All completed edits survive. If exhaustion matters, record success explicitly as in `found` above.
- A visit can set frame words, branch on word expressions and check positions with `if index i = expr in a`. A checked position is fixed for the successful arm, including any nested branches. Loads, stores and swaps require such positions. A nested `repeat` inherits these positions, even when a word that supplied an address changes. Each visit discards its own bindings on exit.
- Inside a `repeat`, another `repeat` may use any of the three limits. Its `break;` and `next;` belong to the inner loop. After the inner loop the outer visit still needs a decision. [Selection sort](../examples/library/selection-sort.vlib) keeps an outer target while scanning a suffix. Element loans and tree walks cannot contain a `repeat`.
- The [grant](Resources.md#bounded-visits) covers two setup steps and the most expensive path for every allowed visit. Execution pays for the paths taken. The author still has to justify that the chosen count suffices for the algorithm.

### Paying for occasional expensive visits

A library can tell V which cursor pays for the expensive paths of a loop. In this example, `pos` is a word parameter and `sum` and `item` are locals.

```v
repeat len(samples) prove { amortize pos by 3; } {
  if pos > 4294967292 { break; }
  if index third = pos + 2 in samples {
    load samples[third] into item;
    set sum = sum + item;
    set pos = pos + 3;
  } else { break; }
  next;
}
```

Every continuing visit here advances by three and stays within the initialized prefix. Other paths may reach `next;` without changing `pos`, as in the [packed readings example](../examples/library/packed-reads.v). V pays for those paths on every visit. A `break;` can change the cursor freely. The proof has no runtime cost. The guards are ordinary charged instructions.

Use one positive literal stride and a parameter, local or state field. The current proof recognizes the overflow guard and last-slot probe shown above, followed on the successful path by a single addition of that stride. The guard prevents word wraparound even for arrays longer than the word range. Annotated loops must be outside other visits and contain no nested repeats. Omitting the clause keeps the ordinary per-visit bound. See [how V checks and prices the proof](Resources.md#amortized-visits).

A fixed helper in an amortized visit must have a step bound independent of array length. It can still spend less on a particular path. For example, the [meter loop](../examples/library/stride-edit.v) uses `call clearAt(meters, pos + 1) into count;` before advancing `pos`. The helper can change its own copy of the argument. Binding the result to `pos` would overwrite the caller’s cursor, so V allows that only if every remaining path breaks. Reading the cursor as an argument is always permitted.

A direct call uses the published bound. A helper promising `n + 5` fails the constant bound check even if its current body costs only five. Publish a verified constant bound or use ordinary `repeat`. The [worked example](Interactions.md#extract-a-helper-from-an-amortized-loop) compares both prices.

## Owners and loans

An `own fn` consumes one ownership context and returns its successor. For example, `own fn f(array, array, word width) returns (array, array)` takes two simultaneous array owners. Products are binary and may be nested with explicit parentheses. An empty block passes its owner through. `first { ... }` and `second { ... }` run a block on one component while its sibling stays live, including any private credits. `reorder (a, (b, c)) to ((c, a), b);` rearranges those owners using each leaf exactly once. Names in a permutation are local to that instruction.

Use [named owner slots](Ownership.md#named-owner-slots) to avoid repeating a path. After `owners ((lower, upper), report);`, the name `upper` selects `first.second` in `len(upper)`, `borrow upper.rootOr(0) into high;` and `focus upper { ... }`. Use `owners (heaps, report);` to select the pair of heaps as one slot instead. The checker validates the full pattern, including unused slots. The declaration adds no charge. A change of layout such as a reorder ends its scope.

`sink` is an opaque linear output capability supplied by the experimental [pipe driver](Pipes.md#redirect-a-partial-write). Each handle occupies one cell with no held credit. An owner can pass it to another function, package it in a private type, or reorder a pair of handles. V code cannot construct, inspect, duplicate or discard a sink. There is no general file-opening operation. The host performs writes and supplies the pair only to a configured recovery policy.

`linear Ticket { Held(pending); }` declares a nominal type with private cases. `exits Attempt { Ready(Ticket); Full(array); }` publishes its cases for external matching. Only the declaring file can `wrap` either kind. `match` is exhaustive and passes each arm its payload. `match first` or `match second` matches a product component and keeps the sibling in place. All arms must produce the same owner shape. An owning `if expression { ... } else { ... }` has the same join rule. Neither block-local words nor internal payloads become pool bindings automatically.

| Operation | Result and obligations |
| --- | --- |
| `checkpoint;` or `checkpoint spare first >= n;` | Finish the preceding part of the proof here, optionally checking a lower bound on the current owner. A [checkpoint](Ownership.md#checkpoints) can also say `checkpoint measure data >= n;`. It adds no runtime charge. |
| `reserve n;` | Returns `reservation` with `ready(pending)` or `refused(array)`. The successful owner holds credits for `fill x;` or `cancel;`. Both close the obligation. Cancellation keeps the initialized prefix and any acquired capacity. Refusal returns the original array. |
| `commit(x, y);` or `trim n;` | Returns `patch`, with `ok(array)` or `short(array)`. Commit replaces a prefix. Trim removes a suffix by default or with `from back`. Use `trim n from front;` for a prefix. Both check initialized length before editing and leave the array intact on `short`. |
| `scratch { ... } else { ... }` | Acquires a header when a cell fits. The success block receives `(array, A)` and returns `(array, B)`. Scope exit drops the leading array and returns `B`. The fallback takes `A` directly to `B`. The release follows the returned position, so reordering can intentionally return a replacement array. |
| `save x;` and `take x;` | Save adds a leading `cell` to the current owner and funds its later consumption. Take consumes that cell and binds its word in the rest of the block. Save is mandatory and insufficient storage is a preflight error. Taking an old word first can fund a replacement cell in the same call. |
| `start;`, `advance item = expr;`, `cancel;` | A built-in walk can save one position and a cleanup credit, yield after one edit and be cancelled with the edits so far. Libraries can also represent resumable work with ordinary private types and saved cells. |

An owning `call f(args);` transfers the entire context to an earlier owning function. `borrow f(args);` lends the array or product for one array call and returns the owners to the context.

| Borrowed helper | Input | Result |
| --- | --- | --- |
| Fixed single-array | `array` | `array`. `borrow f(args) into x;` needs a word-returning helper and binds a fresh immutable word for the remainder of the block. `borrow first.second.f(args) into x;` restores the focused owner and binds in the surrounding block. |
| Fixed edit with readers | `(array, array)` for one reader, `(array, (array, array))` for two, continuing to the right | The same product. The first array is the destination. `borrow f(args) into x;` binds its returned word. |
| Growing single-array | `array` | `loan(array)` with `ok(array)` or `full(array)`. The bare loan discards a scalar result. Use `borrow f(args) then word x { ... } else { ... };` to keep it on success. |
| Preallocated one-reader stream | `(array, array)` | `loan(array, array)` (also spelled `loan`) with `ok` or `full`, each carrying the pair in its original order. The checker requires a preallocation certificate and a growth bound of at most one word per visit with no extra emits. A word-returning stream or capped alias can also use [`then word`](Ownership.md#returning-a-word-from-a-stream). |
| Committing two-reader cursor | `(array, (array, array))` | `commit` with `ok` or `short`, each carrying all three arrays in order. The current checker requires an unguarded cursor ending in a commit. |

Refused loans keep the destination intact, and shared readers are returned unchanged on either exit. These built-in result tags can be matched but cannot be forged with `wrap`.

For an eligible array or stream helper declared `returns word`, [`then word`](Ownership.md#using-a-word-only-on-success) restores the whole ownership context before either block runs. A dotted projection such as `borrow journal.appendRecord(item)` after `owners (journal, index);` lets the success block use the returned word on the other array. The word expires at the end of that block. Both blocks must return the same owner type. A fixed helper can also use this form. Only the success block can execute in that case.

Direct streams accept some safe traversals that the current loan forms cannot express, including guarded reports and multiple emitting readers. For a public enable flag, [test it in the owner](Interactions.md#did-the-report-get-written) and lend the arrays to the unguarded helper. See [ownership and loan examples](Ownership.md#borrowing-an-array-function).

## Pools, exits and credit

`steps` in the pool header starts in the host balance. `draw K;` moves credits into the liquid balance, `release K;` moves them back, and `burn K;` destroys liquid credits. Pool operations run in order. Arrays and word cells must be dropped or consumed before exit. A wrapped owner, reservation, walk or saved cell has to be resolved by a library call.

`array a;` creates an empty owner. `push a 7;`, `pop a;`, `read a 0;` and `write a 0 7;` operate on it directly. Each costs one step before resize costs. Growth on push needs an additional setup step, one step per copied word and space for the replacement block. `move a b;` transfers the live owner to a fresh name and `drop b;` releases the array's storage. Both cost one step. A direct pool push that cannot allocate is a preflight error. Use a fallible library call to branch on a failed allocation.

- `call f(log, src, word amount) then word status { ... } else { ... };` borrows arrays. On success the loans end and the returned word becomes a new pool cell. The binding lasts until it is consumed or dropped. Use `then { ... }` for a success continuation without a binding, or `then push log` to append a scalar result at the ordinary push cost after the loan settles. On refusal only the fallback runs. A selected refusal without an `else` rejects the pool.
- `let (a, b) = call f(a, b, word amount);` moves owners. Inputs and outputs each use pairwise distinct names. The outputs may reuse consumed names and must otherwise be fresh. A pool can bind a named exit as an owner. Case analysis runs inside an owning function, which can return the arrays or another owner. Pool `if expr { ... } else { ... };` takes the first arm on a nonzero word. Immediate `==` and `!=` guards compare exact natural counts with a literal on either side.
- A charged refusal is a normal result of a fallible allocation or short report. A stale handle, invalid call, insufficient grant or insufficient frames is a checking error. A fallback cannot repair a failed entry gate. An unprovable published bound rejects the library before the pool is evaluated. The [ingestion walkthrough](../examples/README.md) follows these cases through refusal, cleanup and retry.

For an array call, the signature gives the number of readers. The remaining arguments are scalar expressions, so `call addw(a, x, 2);` and `call addw(a, word x, 2);` agree when both arguments after `a` are words. For an owning call, keep the `word` marker before a named scalar to distinguish it from an owner. A numeric literal can stand alone. The pool evaluates the arguments on the incoming store, before moving or lending anything. Immediate literals cost zero. Every other argument costs one step per expression node, including both arms of `select`. The [page checksum](../examples/library/checksum.v) spends three steps on `word previous + 1` at each call.

A pool can also `push log next(last);`. A literal is part of the push instruction. Any other expression is evaluated once against the incoming store and charged in addition to the push. Array elements must fit a word. Queue elements are natural numbers. See [metering across contexts](Resources.md#metering-across-contexts).

An array call reserves its body grant plus one dispatch step. Owning grants include dispatch. Both calls require the argument costs in addition to the grant. Nested calls add frames and sequential calls reuse them. Focus, match, wrap and reorder each have a step charge. Words stored in a frame require no pool cells. Cells saved across calls and arrays in scratch scopes do. Credits held in an owner can pay its operations. Only liquid credits and guaranteed immediate refunds can fund the next liquid gate.

## Publishing a resource contract

An array `steps at_most E` checks and advertises a body ceiling. Expressions use naturals, `+`, `*`, `n` and `bits(n)` or `bits(n+offset)`. Here `n` sums initialized array lengths at entry, counting each formal input position. An inferred direct reservation can use concrete lengths, spare capacity or an entry guard. An explicit ceiling fixes the advertised reservation.

A `contract fn` alias publishes a checked body ceiling, frame cap and refusal-step cap for a one-reader stream. Write `append capped count on full steps at_most R = provider;` after the step and frame caps. With entry destination length `d`, reader length `m` and an incoming limit `k` in the designated word position, the contract caps growth at `a = min(m, max(0, k-d))`. If the destination has fewer than `a` spare slots, preallocation needs `d+a` free cells for the replacement. The alias adds no dispatch step. The caller can use a guaranteed refusal refund based on `R`, and preflight charges the full body ceiling on success. See [capped stream contracts](Resources.md#capped-stream-contracts).

Owning functions can add `prove { ... }` between their result and body. For example, this checked adapter publishes the resource behavior of a fallible append.

```v
fn appendSample(mut array log, word sample) steps infer {
  try reserve log else return;
  push log sample;
}

own fn trySample(array, word sample) returns loan(array)
prove {
  grant <= capacity + 5, extra_cells <= 2*capacity + 1, frames <= 2;
  progress with 0 free_cells;
  on full extra_cells <= 0, growth <= 0;
} {
  borrow appendSample(sample);
}
```

| Clause | What the caller can rely on |
| --- | --- |
| `grant <= G`, `frames <= F` | Sufficient liquid credits at entry and a bound on simultaneous frames. Grant includes dispatch and may exceed actual work. |
| `extra_cells <= P` | Peak increase above entry occupancy, including copy overlap and temporary storage. |
| `amortized steps <= P, slots <= W;` | Optional [bounds for repeated calls](Modularity.md#repeating-a-call-through-a-contract). One unconditional pair of nonnegative affine expressions in word arguments. Steps include dispatch. Slots cover the increase in logical length, including pending reservations. Neither expression may depend on entry capacity. |
| `net_debit <= D`, `growth <= R` | Bounds on the liquid grant less immediate refund and the footprint increase still present on return. These let a following call reuse credits or cells. They default to grant and peak at a contract boundary. |
| `progress with W free_cells;` | Sufficient unallocated cells at entry when grant and frames are funded. A normal refusal qualifies. An execution can sometimes return below the allowance, depending on the path. |
| `on Tag ...` | Public top-level exit caps, or `on Tag implies width == 0;` and `on Tag implies width > 0;` for word facts. The proof must cover every compatible path to that exit. |
| `spare first >= width;`, `on Ready measure allowance >= width;` | Minimum spare capacity on a particular array or a named amount on an opaque owner. A measure projects spare slots, reserved width or a nested owner's published measure through a single private constructor. Bounds can refer to a literal, a word parameter or an input observation such as `input.allowance`. These facts follow the owner through products and permutations. |
| `when width == 0 ...`, `when a == b infer;` | Checks a bound for a word equality case or displays the inferred price for that case. Proof clauses impose no runtime assertions. |

Owning prices use `capacity` for the entire incoming footprint minus one. This is the capacity of a single array. On a product it includes all but one header along with both arrays' slots, so the bound for a focus can be loose. The time caps accept nonnegative quadratic expressions in `capacity` and word parameters. Storage bounds and the progress allowance are nonnegative affine expressions, and frames are a natural literal. An inconclusive coefficient comparison can reject a valid bound.

An owning `call contract f(...);` uses explicit unconditional grant, extra-cell and frame caps and the published exit facts. It can also use a published amortized pair. Without a progress clause it still depends on the linked provider's space requirement. Publish progress for replacement. The default check fixes the full port types. Use [`--opaque`](Modularity.md#choosing-a-boundary-when-a-representation-changes) to compare named resource contracts across private layouts when rebuilding a client. Ordinary `call` can use facts from the linked implementation. Both execute the selected provider. The checker still uses concrete data to preflight the rest of a closed pool, so a replacement that meets the library contract may take a different path and require the rest of the schedule to be checked again. See [provider conformance and substitution](Modularity.md) and [resource sequencing](ResourceFlow.md#the-common-rules).

## Scope limits

0.1 covers the library checker and the closed-pool interpreter. The experimental [byte-stream driver](Pipes.md) also runs checked owning functions on stdin or replayed events. Register workers, queues and task slots also exist in the executable, along with [terminals](Terminal.md) and optimizer and scheduler studies. For library-only pools use `slots 0`. The library language has no general recursion, higher-order contracts or arbitrary continuation capture. The checked promises concern abstract receipts and admission. Physical memory, deadlines, host I/O and whole-program functional correctness are outside them. See the [proof boundaries](Review.md#open-proof-obligation).
