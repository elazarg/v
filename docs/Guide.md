# V programming guide

[Back to the README](../README.md) · [Build and test](#build-and-test) · [Project files](#project-files)

Run the commands below from the repository root.

- [Compare pool runs](#compare-pool-runs) to find out when an allocation succeeds and what a retry costs.
- [Array libraries](#reuse-an-array-library) cover imports, provider contracts, fallible growth, search and call estimates.
- [Binary I/O](Pipes.md) connects an owning library function to stdin, stdout or a replay with partial writes.
- [Games and algorithms](#play-a-game-or-try-an-algorithm) include interactive terminals and recorded sessions.
- [Checking and running](#check-a-program-and-run-it) covers fuel and frame limits. [Pricing a lowering](#price-a-lowering) compares implementation costs.
- [Pool budgets](#budget-a-pool) cover credit, allocation, borrowing and results.
- [Library language reference](Language.md) explains which forms compose. The [grammar](#language) gives the syntax and receipt formats.
- [Owning functions](#return-an-owner-with-unfinished-work) cover linear tickets, suspension, scratch space and multi-array reports.

## Build and test

The project uses Lean 4.37.0, pinned in [lean-toolchain](../lean-toolchain), with no external Lean dependencies. From the repository root, run the following with Lake on your path.

```sh
lake build
lake test
```

The [clean build](../.github/workflows/check.yml) records the revision, Lean toolchain and checker digest. The tests compile the V snippets from the README, walkthrough and library reference. They discover the programs under [examples](../examples), compare direct and inline execution of register and array functions, compare command sessions and pool traces with saved output, and check that the examples cover the language's syntax. See [how to add a workload](workloads.md#adding-an-example).

For the longer checks, `bash tests/replay.sh` reproduces the development reports and compares them byte for byte. On Linux with GNU time, `python3 tests/pool_memory.py .lake/build/bin/v --check` runs the [pool memory regression](Resources.md#checker-memory).

## Compare pool runs

Try the [ingestion walkthrough](../examples/README.md). Start with a comparison, then look at a single run in detail.

```sh
lake exe v explore examples/library/ingest.v --cells 8,9,11
lake exe v trace examples/library/ingest.v --cells 11
lake exe v funding examples/library/ingest.v --cells 11
```

`explore` starts each run from the same source and changes only the settings you supply. One option can take a comma-separated list. The other options can each take one natural number. Use single values with `check`, `trace`, `trace-index` and `funding` on pool programs.

| Option | What changes |
| --- | --- |
| `--cells`, `--slots`, `--frames` | The pool's storage, task slot or stack frame limit |
| `--steps` | The host's initial credit balance. All transfers stay as written. |
| `--draw` | The opening transfer from the host to the pool. The first operation must be a `draw`. |

For example, `--steps 60 --draw 55` leaves five credits with the host. Reducing only the host balance to 60 would make the original draw of 128 impossible.

Read `need`, `spent` and `returned` at the pool call boundary. They include the cost of dispatch and reading arguments. A refused allocation can spend credits and return the rest. A wrapper may handle `full` internally, so inspect the returned data as well. Every owned array must eventually be consumed. The `drop` lines show the words just before releasing the array.

For an owning call, `explore` reports two views of the same inputs. The receipt gives the linked path's `need`, actual `spent`, credits `returned` and total `pool_held` across all owners afterward. The next line gives a sufficient grant, free cells for progress and frame capacity from the compiled function. Both step figures include dispatch and argument reads. These allowances can exceed the resources the selected path needs. Progress includes returning a handled refusal. See [comparing providers](Modularity.md#reading-a-call-allowance).

If preflight rejects a configuration, `explore` prints the reason, continues with the other configurations and exits with status 1. A handled refusal counts as an ordinary run. For scripts comparing archived errors, `V_DIAGNOSTICS=short` keeps just the first line of a fatal diagnostic on stderr.

## Reuse an array library

The [delta codec](../examples/library/codec.vlib) exports four functions. [One client](../examples/library/counter.v) records counter changes from a checkpoint. [Another](../examples/library/accelerometer.v) applies the same transformation twice to record changes in the increments. Neither client copies the library.

```sh
lake exe v check examples/library/codec.vlib
lake exe v trace examples/library/counter.v
lake exe v trace examples/library/accelerometer.v
```

In a `.v` pool program, put `use` **inside the braces**, before any local declarations or operations. Save this client next to `codec.vlib`. The trace shows a single delta of 3.

```v
pool steps 32 cells 2 slots 0 frames 1 {
  use "codec.vlib";
  draw 32;
  array samples;
  push samples 11;
  call encode(samples, 8);
  drop samples;
}
```

In a `.vlib` library, imports go at the top of the file. After imports, both pools and libraries can interleave linear types, ownership functions, array functions and stream contracts. Imports resolve relative to the importing file. V loads each canonical path once, rejects cycles and checks each library against its own dependencies. Types and functions have separate namespaces. Each visible name must be unique within its namespace in the current scope. By default an import also exposes the library’s public dependencies. To narrow the surface, put `export Room, prepare;` after imports in the [library](../examples/library/prepare.vlib). This keeps its ticket operations private to callers who import only this file. Ownership functions may also borrow local array functions declared later in the same file. The linker checks the array functions first.

### Switch implementations under one contract

The [shortlist library](../examples/library/shortlist.vlib) publishes two names. Here is one of them.

```v
use "heap.vlib";

contract fn smallest(mut array dst, array values, word k)
  steps at_most 77*n*n + 113*n + 7 frames 3
  append capped k on full steps at_most 3 = nsmallest;
```

Changing the import to `selection.vlib` switches providers. Both pass the same checks for work, frames, allocation and returning the unchanged destination on refusal. With an empty destination and four inputs the body grant is 1,691 steps. Refusal returns at least 1,688. The [client](../examples/library/shortlist.v) drops a temporary buffer and retries with exactly the required credit. Extra savings on success appear in the trace.

```sh
lake exe v check examples/library/shortlist.v
lake exe v trace examples/library/shortlist.v
python3 -B tests/shortlist.py
```

The [substitution theorem](../V/Substitution.lean) covers decisions based on the [public resource receipt](Resources.md#capped-stream-contracts). Exact result lengths and ordering still need separate evidence. Call the provider directly to request its own tighter price.


```text
fn encodeTwice(mut array buf) steps infer {
  call encode(buf, 0);
  call encode(buf, 0);
}
```

The two calls reuse the same child frame. Each includes one step to read the zero argument and one for invocation. With `encode` priced at `9*n + 1`, V infers `18*n + 6` steps and two frames for `encodeTwice`, including its own frame. A caller can continue editing because the signature guarantees unchanged length and capacity. [Array calls and storage effects](Resources.md#composing-array-functions)

The [encoder calibration library](../examples/library/levels.vlib) passes a scalar between two helpers. V infers a five-step bound for `firstPhase` because every path through its loop returns on the first visit. The empty input uses the fallback.

```text
fn calibrate(mut array buf, word origin) returns word steps infer {
  call firstPhase(buf, origin) into origin;
  call subtractPhase(buf, origin);
  return origin;
}
```

A pool can use a result too. In the [packet example](../examples/library/packet.v), `call checkword(payload, 0) then push payload;` appends a check word after the loan ends. Run `lake exe v trace examples/library/packet.v` to see the two charges.

The [journal](../examples/library/journal.vlib) returns a checksum after appending a record. Its [retry client](../examples/library/journal-retry.v) handles refusal before any write. A successful zero goes into the queue. A refusal produces no word.

```text
call appendRecord(log, 1) then push receipts else {
  drop scratch;
  call appendRecord(log, 1) then push receipts;
};
```

### Write a variable-length frame

The [framing library](../examples/library/framing.vlib) doubles each zero and writes a two-word terminator. It returns the original payload length. A call can resize the destination several times.

```text
fn stuffFrame(mut array dst, array payload) returns word steps infer {
  state frame {
    raw = 0;
  }
  for x in payload {
    set frame.raw = frame.raw + 1;
    if x == 0 { emit dst 0; }
    emit dst x;
  }
  emit dst 0;
  emit dst 1;
  return frame.raw;
}
```

`check` infers `26*n + 23` steps, one frame and at most `2 + 2*len(payload)` additional words. A dry pass predicts peak storage before the first write. If that peak would exceed the pool, the caller recovers the original destination and all unused steps. The [client](../examples/library/framing.v) releases a staging buffer and retries. The [concatenation library](../examples/library/concatenate.vlib) borrows two inputs simultaneously and returns a seeded checksum.

```sh
lake exe v check examples/library/framing.vlib
lake exe v trace examples/library/framing.v
lake exe v trace examples/library/concatenate.v
```

### Continue after fallible growth

The [journal wrapper](../examples/library/continued.vlib) uses `let acc = 0;` followed by `try call appendRecord(buf, item) into acc else return;`. Success binds the check word and resumes with the new length. A scan adds every word, including the appended one, to the checksum. Refusal propagates without scanning or delivering a result.

### Unseen library trials

All example libraries are development workloads. The [evaluation protocol](Evaluation.md) separates first attempts on unseen tasks from development reruns.

* [Sorted arrays](../trials/01-bisect/README.md) passed 310 of 354 cases on the frozen checker. The remaining client required a [batch call](Resources.md#calling-a-helper-for-every-input-word) on a growing destination. The revised checker passes all 354 cases with the same V source.
* [Bounded selection and merge](../trials/02-heapq/REPORT.md) matched all 205 reference outputs. **None of the five operations met its time requirement.** Repeated insertion took quadratic work even when merging a sorted array with an empty one. Selecting zero words still reserved space for the entire input.
* [Parcel weight audit](../trials/03-parcel-audit/REPORT.md) passed 13 of 14 cases with each provider. The client computed a pair count inside V but could only pass literal arguments from a pool. A [new V client](../trials/03-parcel-audit/DEVELOPMENT.md) now passes all 14 and four additional cases with each provider.
* [Latency review](../trials/04-latency/REPORT.md) passed all 18 held-out cases with each provider. The [submitted V client](../trials/04-latency/attempt/review.v.in) computes the rank, uses the public selector and returns every qualifying index in acquisition order, including ties. A separate 109-case sweep passed with both providers.
* [Sensor clipping](../trials/05-clipping/REPORT.md) passed all 22 hidden cases and 260 additional cases with each provider. It used both selectors to clip a window and found the earliest longest run of changed readings.
* [Resumable telemetry](../trials/06-telemetry/REPORT.md) tested a new library behind an opaque owner. Both submissions returned all 20 arrays correctly and released all resources. **Neither met the full specification.** One reread consumed readings. The other scanned during close and exceeded its grant in 15 cases. A later [development replay](../trials/06-telemetry/private/README.md) keeps two private words and exercises all 238 prefixes with the original input layout.
* [Offline parcel intake](../trials/07-intake/REPORT.md) staged all 22 initial batches correctly with either provider. Only 3/23 complete scenarios passed. An owning function could find a provisional record but could not remove it in place. The [development replay](../trials/07-intake/development/README.md) now passes 23/23 with each provider using [suffix removal](../examples/library/rollback.vlib), [projected loans and reverse scans](../examples/library/backfill.vlib). Using a [visit limit](../trials/07-intake/development/README.md#limiting-the-numbering-scan) reduced the direct grant for finishing five tickets after 1,025 words from 15,508 to 123.
* [Audited reports](../trials/08-reports/REPORT.md) passed 18/18 cases with each provider. The client records receipt, tries to update history and logs a loss if history growth fails. A local copy in the second provider costs two steps per invocation. Both give the same caller bounds.
* [Stock transfers](../trials/09-stock/REPORT.md) passed 25/25 cases with each of two independently written libraries. Both moved stock between two owned arrays with zero free cells. A follow-up client proved the same resource bounds even with a deliberately faulty provider that created stock.
* [Print queue](../trials/10-print/REPORT.md) failed the grant proof before running a single hidden case. A capacity bound for suffix removal admitted the unchanged client and all 99 prefixes with both providers. The [shorter version](../trials/10-print/development/client.vlib) removes a prefix with `trim width from front;` and needs no word-sized index for the shift.

A separate [settlement experiment](Ownership.md#settlement-and-the-next-request) shows why a caller may need a guarantee about a particular owner. Two executions finish with the same data and resource totals. Only one can repeat a reservation on the first array. An [owning library](../examples/library/spare-retry.vlib) can publish `on Kept spare first >= 3;` in its proof block to identify the array that can retry. The [client](../examples/library/spare-retry.v) exercises both acquisition orders with zero free cells. See [spare capacity on a public exit](Ownership.md#spare-capacity-on-a-public-exit).

### Merge two streams

```text
fn merge(mut array dst, array left, array right) steps infer {
  for x in left, y in right prefer x <= y as item {
    emit dst item;
  }
}
```

The predicate chooses a head while both inputs have words. The loop consumes the rest of the surviving input without comparisons. For two sorted arrays this gives stable merge. V checks `6*n + 2` steps, one frame and space for one output per input. With a fresh destination the call needs constant scratch space. [The same loop](../examples/library/combine.vlib) also schedules events by priority and computes a checksum.

On the [development replay](../trials/02-heapq/README.md#development-replay-with-two-input-cursors), merge met its resource requirements. The largest charge fell from 172,249 to 768 steps. All 205 outputs still match. The [insertion selectors](../examples/library/selection.vlib) fit the result space but take quadratic time when the count equals the input length. The [heap replay](../trials/02-heapq/README.md#development-replay-with-heaps) meets the time and space requirements for all five entries.

### Limit growth while continuing to process input

The [heap library](../examples/library/heap.vlib) keeps at most `k` words on an empty destination. Once full, a better candidate can replace the root. A final pass puts the selected words in order.

```text
fn nsmallest(mut array dst, array values, word k) steps infer {
  if k == 0 { return; }
  for x in values {
    if len(dst) < k { call append_max(dst, x); }
    else { call replace_max(dst, x); }
  }
  call sort_max_heap(dst);
}
```

The checker verifies that the second helper preserves length. If the first may append, V reserves the possible growth before the first edit. With 128 inputs and `k = 1`, this takes one output slot. The [telemetry log](../examples/library/telemetry.v) uses the same [length test](Resources.md#calling-different-helpers-below-and-at-a-limit) to accumulate overflow readings.

The [leaderboard](../examples/library/scores.v) defines a named visit, `submit`. A live score calls it once. A batch of remote scores calls it in a loop. Both calls share the same rule for replacing a score when the board fills. The checker sees the stable limit argument and allocates once for the whole batch. [Named visit rules](Resources.md#named-visits)

With `m` inputs and `r = min(k,m)`, the two selectors take `O(1 + m log(1+r))` steps and at most three frames. On 128 ascending inputs, selecting all 128 cost 37,480 steps, down from 140,228 with insertion. Selecting one cost 4,473 steps, up from 3,957. [Derivation and measurements](../trials/02-heapq/README.md#deriving-the-bounds)

### Reverse an array in place

```text
fn reverseCapture(mut array capture) steps infer {
  for pair in 0 .. len(capture) / 2 {
    swap capture[pair] capture[len(capture) - 1 - pair];
  }
}
```

The [indexed loop](Resources.md#walking-an-array-by-index) uses natural numbers for addresses. V checks every subtraction and both bounds without hints. The loop spends `3 + 12*floor(n/2)` steps. Its public bound is `6*n + 3` in one frame. Lean [proves](../V/ReverseProof.lean) that compiling and running this syntax tree reverses any buffer. The [capture client](../examples/library/indexed.v) also loads, edits and stores adjacent pairs using wrapping 32-bit arithmetic.

### Follow a path through a tree

[Heap repair and lookup](../examples/library/descent.vlib) choose the next array index from data. The cursor starts at zero. The following fragment visits the left spine of a tree stored in breadth-first order.

```text
descend i in a {
  load a[i] into value;
  if index child = 2*i + 1 {
    next child;
  } else { break; }
}
```

The checker proves that a successor at least doubles the one-based index. The bounds test makes `child` available only on success. An empty array skips the body. V infers `33*bits(n) + 8` steps for the full max-heap sift and `17*bits(n) + 8` for membership lookup. Each uses one frame. [Traversal rules](Resources.md#descending-through-an-array) · [Example trace](../examples/library/descent.out)

The reverse walk, `ascend i in a`, starts at the last word. A checked parent probe `if index p = (i - 1) / 2` takes its failure branch at the root. The [heap example](../examples/library/heap.v) uses this both to repair after appending and to sum the labels along a path.

### Search with a logarithmic budget

```text
fn bisect_left(mut array sorted_words, word key) returns word steps at_most 4*bits(n) + 6 {
  let position = 0;
  partition item in sorted_words while item < key into position;
  return position;
}
```

`partition` finds the first false index when the predicate holds on a prefix. The caller is responsible for that ordering. Lean proves that every access is in bounds for any input. `bits(n)` is the bit length of `n`, with `bits(0) = 1`. The maximum search reservation at length 47 is 30 steps. [Search library](../examples/library/search.vlib) · [Proof and charges](Design.md#binary-partition-search)

### Limit the work of a scan

```v
fn clearRecent(mut array log, word count) steps infer {
  for event in reverse log limit count {
    set event = 0;
  }
}
```

The loop reads `count` once and visits up to that many initialized words from the end. Omit `reverse` for the front. Both estimates, `3*n + 2` and `3*count + 2`, are proved. At a concrete call the checker takes the smaller. The [alert library](../examples/library/window.vlib) uses the same [rule](Resources.md#limiting-a-scan) to publish a two-pass grant independent of array length.

### Quote a call before executing it

`v quote FILE NAME MODE LENGTH CAPACITY [INPUT_LENGTH ...] [--words WORD ...]` accepts the destination length and capacity followed by the length of each read-only input. Use `direct` or `inline`, or repeat the `direct-all` or `inline-all` mode printed by `price auto`. The quote excludes the outer invocation tick. The ceiling applies to every split of the same total length.

```console
$ lake exe v quote trials/01-bisect/attempt/batch.vlib insert_batch direct 47 64 0
insert_batch reserved=2 frames=2 ceiling=95506 (direct)
$ lake exe v quote trials/01-bisect/attempt/batch.vlib insert_batch direct 0 0 47
insert_batch reserved=46955 frames=2 ceiling=95506 (direct)
```

Once V proves that an append has a spare slot, it can drop the potential copy cost from the grant. A batch pays for at most one copy of the initial prefix. For example, appending one word to 100 initialized words needs two body steps with a spare slot and a grant of 102 when full.

A leading `if k == 0 { return; }` in a stream lets the caller skip the traversal and its allocation. Provide the scalar arguments in declaration order to select the appropriate path. Omitting them gives a bound for every path.

```console
$ lake exe v quote examples/library/heap.vlib nsmallest direct 0 0 128 --words 0
nsmallest reserved=2 frames=3 ceiling=83463 (direct)
$ lake exe v quote examples/library/heap.vlib nsmallest direct 0 0 128 --words 1
nsmallest reserved=7866 frames=3 ceiling=83463 (direct)
```

`check` prints the inferred reservation rule along with the single-size ceiling. Explicit `steps at_most` contracts still reserve their published amount. [Length and capacity rules](Resources.md#quoting-a-stream-call)

## Play a game or try an algorithm

[Watchfire](../examples/games/watchfire.v) is a game against the wind. Enter `take 1`, `take 2` or `take 3`. Whoever takes the last ember wins. Use `status` to check the pile or `quit` to leave.

```sh
lake exe v play examples/games/watchfire.v --meter
```

A terminal program has persistent state. Each command gets a fresh budget. The checker prices every handler before reading input, including the largest allowed loop and the more expensive branch. The meter reports the work actually performed and the peak frame reservation for each turn.

```console
$ printf 'fib 12\nsquare 10000\n' | .lake/build/bin/v play examples/algorithms/algorithms.v --meter
Bounded integer algorithms. Type help for commands.
meter steps 1/1915 frames 0/1
fib 144
meter steps 121/1915 frames 0/1
square root 100
meter steps 1915/1915 frames 1/1
```

The Fibonacci loop uses `repeat min(value, 30)` after rejecting inputs above 30. This gives the checker a fixed ceiling while letting smaller inputs finish sooner. The terminal meter counts abstract instructions and call frames. Terminal arithmetic uses Lean natural numbers.

The [workload guide](workloads.md) also covers [Blue Lantern](../examples/games/blue-lantern.v), a diving puzzle, a [calculator with undo](../examples/terminal/calculator.v), and a [loyalty counter](../examples/terminal/tickets.v) with nested calls and receipts. The [terminal reference](Terminal.md) gives the grammar and cost rules.

## Check a program and run it

[examples/nested.v](../examples/nested.v) calls `step` inside two nested loops. Checking prints the contracts in declaration order.

```console
$ lake exe v check examples/nested.v
step(n) steps exact 1 frames 0 register {zero -> positive, positive -> positive}
nested(n) steps exact 3*n*n + 2*n + 1 frames 1 register {zero -> unknown, positive -> positive}
```

The arguments to `run` are the file, function name, `n`, initial register, fuel, and an optional frame capacity. At `n = 2`, the four calls increment the register four times and the whole function consumes 17 steps. They run one at a time and reuse the same call frame.

```console
$ lake exe v run examples/nested.v nested 2 10 21 1
register = 14, fuel remaining = 4
$ lake exe v run examples/nested.v nested 2 10 16
insufficient fuel
$ lake exe v run examples/nested.v nested 2 10 21 0
insufficient frames
```

`run` checks the whole file before executing the selected function. It writes errors to standard error and exits with a nonzero status.

[examples/contracts.v](../examples/contracts.v) shows how an upper bound passes through a call. At `n = 2`, the advertised budget for `adjust` is 15 steps and execution uses 11.

```console
$ lake exe v check examples/contracts.v
addTwo(n) steps at_most 4 frames 0 register {zero -> positive, positive -> positive}
adjust(n) steps at_most 7*n + 1 frames 1 register {zero -> unknown, positive -> unknown}
$ lake exe v run examples/contracts.v adjust 2 0 15
register = 2, fuel remaining = 4
```

[examples/over-budget.v](../examples/over-budget.v) declares a one-step budget for a function that needs two steps. The check exits with status 1.

```console
$ lake exe v check examples/over-budget.v
examples/over-budget.v: in addTwo: cannot prove 2 ≤ 1 by coefficient comparison (at n=0, estimate 2 exceeds limit 1)
```

## Price a lowering

`price` checks the source file, then computes the cost of the selected backend for the named function. The `direct` backend keeps calls and their one-step charge. The `inline` backend substitutes each callee body, saving one step per call. In the nested example that saves `n*n` steps.

```console
$ lake exe v price examples/nested.v nested direct
nested(n) target steps exact 3*n*n + 2*n + 1 frames 1 (direct)
$ lake exe v price examples/nested.v nested inline '1 + 2*n*(n+1)' 0
nested(n) target steps exact 2*n*n + 2*n + 1 frames 0 (inline)
target budget at_most 2*n*n + 2*n + 1 verified
target frame budget 0 verified
```

The optional quoted expression sets an upper bound on target steps. It can be a polynomial in `n` and `bits(n + K)` or an `ifzero(Z,P)` pair. Add a natural number after the step budget to also cap the target's call frames. The displayed frame count comes from the lowered code. With the same step budget under `direct`, pricing prints the target cost and reports the budget failure on standard error with exit status 1.

```console
$ lake exe v price examples/nested.v nested direct '1 + 2*n*(n+1)' 2>&1
target budget failed: cannot prove 3*n*n + 2*n + 1 ≤ 2*n*n + 2*n + 1 by coefficient comparison (at n=1, estimate 6 exceeds limit 5)
nested(n) target steps exact 3*n*n + 2*n + 1 frames 1 (direct)
```

Use `auto` to ask for a target that meets a budget. V tries direct calls first and then inlining. The first target with a proof of the same register effect and sufficient step and frame budgets wins. With no limits, direct calls win. This is a feasibility search over two candidates. Source contracts are checked independently.

```console
$ lake exe v price examples/terminal/tickets.v postBatch auto '6*n + 1' 0
postBatch(n) target steps exact 6*n + 1 frames 0 (inline)
target budget at_most 6*n + 1 verified
target frame budget 0 verified
```

`price` lowers declarations in source order and reuses each callee's cached target summary. This avoids traversing the expanded call tree, which can be exponentially larger than the source. The standalone whole-body lowering API can still perform that traversal. `run` executes the source body with its original step and frame charges.

### Price a library function

`price` also accepts a `.vlib` or a checked pool client. Array targets use a single polynomial limit and include the entry frame. Direct pricing respects published callee budgets. Inline pricing rechecks the linked bodies with nested dispatch costs removed. This can also recover slack in a declared budget.

```console
$ lake exe v price examples/library/continued.vlib appendAndVerify direct
appendAndVerify(n) target steps at_most 5*n*n + 6*n + 31 frames 4 (direct)
$ lake exe v price examples/library/continued.vlib appendAndVerify auto '11*n + 28' 1
appendAndVerify(n) target steps at_most 11*n + 28 frames 1 (inline)
target budget at_most 11*n + 28 verified
target frame budget 1 verified
```

If the default array estimate fails a step target, `price auto` can try the ordinary loop bound in the same call mode. This matters for a loop that returns its first element. Its four-step bound can be replaced by `3*n + 3` when the requested limit allows only three steps on an empty input. The CLI reports this choice as `direct-all` or `inline-all`. Both `price` and `quote` accept those modes to reproduce the same proof.

Pool preflight and `trace` still use source contracts. Each array derivation carries checked resource bounds. The test suite compares their behavior on example inputs. [Proof scope](Design.md#pricing-array-libraries)

## Budget a pool

A source file can end with one pool after its function declarations. A pool can also stand on its own. The header `pool steps K cells C slots S frames F` gives the starting host balance, the shared cell capacity for words, queues and arrays, the task slot capacity, and the frame capacity shared by job dispatches and borrowed-array calls. Liquid fuel starts at zero. A pool runs its commands in order and must finish with every word, queue and array dropped and every task dispatched or canceled. Tasks run to completion when dispatched without creating OS threads.

```text
pool steps 25 cells 3 slots 0 frames 0 {
  draw 20;
  queue q;
  push q 5;
  push q 8;
  pop q;
  move q r;
  drop r;
  release 2;
  burn 1;
}
```

| Command | Liquid fuel and capacity |
| --- | --- |
| `draw K;` | Move `K` from the host balance to liquid fuel. |
| `release K;` | Return `K` of liquid fuel to the host balance. |
| `burn K;` | Remove `K` of liquid fuel from the pool. |
| `queue q;` | Pay 1 and occupy one cell for an empty queue. |
| `array a;` | Pay 1 for an empty word array. Its header occupies one cell and its initial capacity is zero. |
| `push a V;` | Pay 1 to append a word. At full capacity, pay one extra step plus one per copied word. Capacity starts at one and doubles on later growth. Both buffers occupy cells during a resize. |
| `pop a;` | Pay 1 to remove the last initialized word. Capacity stays fixed. |
| `read a I;` or `write a I V;` | Pay 1 to read or replace an initialized word at a zero-based index. |
| `muladd a M A;` | Pay 1 for setup and 1 per initialized word to multiply by `M` and add `A`. A nonzero final carry is appended at the usual push cost. |
| `push q V;` | Use one cell and pay 3. The push spends 1 and stores 2 as potential to pay for a later reversal. |
| `pop q;` | Pay 1 and return one cell. If the front is empty, reverse the back using its stored potential. |
| `move a b;` | Pay 1 to transfer a word, queue, array, or task to a fresh handle. |
| `drop q;` | Pay 1 plus the number of queued values up front. Return the queue's cells and unused potential. |
| `drop a;` | Pay 1 and release the array header and all its capacity cells. |
| `spawn job worker(N, X);` | Pay 1 and occupy one task slot. The task starts with zero private fuel. |
| `spawn job worker(N, pop q);` | Pay 2 to dequeue the oldest value into a new task, return one cell, and occupy one slot. Queue potential pays for any reversal. |
| `grant job K;` | Pay 1 and transfer `K` of liquid fuel to the task. |
| `dispatch job;` | Pay 1. The task must have enough private fuel for its inferred or declared entry bound, and its frame requirement must fit the pool. Return remaining private fuel and free the slot. |
| `cancel job;` | Pay 1, return all private fuel, and free the slot. |
| `word k = min(8, len(a) / 2);` | Evaluate an exact natural count, check that it fits in 32 bits, and allocate one word cell. |
| `set k = 0;` | Overwrite a live word. Both binding and assignment cost the expression plus one step. |
| `drop k;` | Spend one step and release the word cell. |
| `if k == 0 { ... } else { ... };` | Pay for the expression and one comparison, then execute the selected block. A general word test such as `if k > 2` takes the first arm on a nonzero result. |
| `call f(a, word k) then word x { ... } else { ... };` | Pass a word by value. A name costs one step and `word k + 1` costs three. On success bind the result for one step and one cell, then run the block. On refusal run only the fallback. |
| `call f(a, V) else { ... };` | Pay 1, reserve the callee's frame depth and full step budget, and lend it the array. Return the array and unused fuel before running any fallback. |
| `call f(a, V) then push q;` | After the ordinary call charge and refund, push the returned word into a queue or array at the usual cost. The destination can be `a` itself. An optional following `else` handles a refused reservation in `f`. |

`draw`, `release`, and `burn` transfer or remove fuel without an instruction charge. Try the queue example with the static checker.

```console
$ lake exe v check examples/pool.v
pool work<=11 host=7 free>=6 burned=1 peak cells=3 slots=0 frames=0
```

The first pop reverses the two stored values, paying four reversal steps with their potential. It removes the oldest value, `5`. The move transfers ownership of the remaining queue before the drop returns its cells.

The task example gives `worker(3, 4)` a private fuel grant of 13. Its advertised budget is 12 steps and it needs one frame. The checker credits only the one step it can guarantee will remain in the job. The trace runs the body, which spends 10 steps, returns register `7`, and refunds three steps to the pool. The dispatch line adds one step for dispatch itself.

```console
$ lake exe v trace examples/tasks.v
draw 20 | work=0 host=5 free=20 held=0 cells=0 slots=0 burned=0
spawn job worker(3, 4) private=0 required=12 | work=1 host=5 free=19 held=0 cells=0 slots=1 burned=0
grant job 13 private=13 | work=1 host=5 free=5 held=13 cells=0 slots=1 burned=0
dispatch job -> 7 returned=3 | work=11 host=5 free=7 held=0 cells=0 slots=0 burned=0
release 5 | work=0 host=10 free=2 held=0 cells=0 slots=0 burned=0
total host=10 free=2 work=13 burned=0
```

The [pipeline](../examples/pipeline.v) uses `spawn first calibrate(2, pop ready);` to feed a buffered reading to a worker. Try `lake exe v trace examples/pipeline.v` to see both readings, the refunded trial grant and one slot reused for all three jobs.

[Queue example](../examples/pool.v) · [Task example](../examples/tasks.v)

### Explicit word storage

[The limb example](../examples/limbs.v) assembles the 97-bit integer `123456789012345678901234567890` in decimal groups using `muladd`. Array indices start at zero. Words, multipliers, and addends range from 0 through `4294967295`. An array represents a number in little-endian base 2³² and retains any initialized high zero words.

```console
$ lake exe v check examples/limbs.v
pool work<=28 host=0 free>=0 burned=0 peak cells=7 slots=0 frames=0
```

Run `lake exe v trace examples/limbs.v` to see the four words and the resize peak. An array occupies one header cell plus its capacity. The largest resize keeps the old two-word allocation live while allocating four new cells, giving seven cells at the peak. [Saved trace](../examples/limbs.out) · [Workload exercise](workloads.md#explicit-limb-arithmetic)

### Mutating an array through a borrow

Declare array functions in a library or inside the pool before its operations. A function borrows one mutable array, then zero or more read-only arrays, then word arguments by value. Its budget is inferred or declared as `steps at_most EXP`, where `n` sums the initialized lengths of all array arguments, counting each position once. A pool call lends the array and reserves the advertised steps plus one invocation step and the full frame depth. On return, the caller regains the array and all unused steps. For calls through a capped contract, preflight credits only the guaranteed refund. The optional `else` block runs when allocation fails or a report is too short for a commit. That failure leaves the array unchanged. An ordinary early return keeps completed writes. [Return and refund rules](Resources.md#returning-early-with-a-borrowed-array)

| Array function statement | Effect and step charge |
| --- | --- |
| `let x = expr;` or `state s { x = expr; }` | Initialize private words in declaration order at the start of the function. Each costs the expression plus one assignment per pass. Use `s.x` to read or update a field. |
| `if index i = offset in buf { ... } else { ... }` | Check a word against initialized length. Both arms can nest tests, counted loops and ordinary repeats. Omit an empty `else`. Pay for the expression, one test and the selected arm. [Single-position access](Resources.md#checking-one-position) |
| `partition x in buf while x < key into pos;` | Binary search over a true prefix. Pay 2 plus the probe count times one plus the predicate cost. |
| `try call f(buf, expr) into w else return;` | Propagate refusal for one exit step, or bind the result and continue at the new length. Omit `into` for a void child. |
| `emit dst expr;` | Append in a function with read-only inputs. A scan can guard the emit with `if x == 0 { ... }`. [Planning and charges](Resources.md#variable-length-output) |
| `try reserve a else return;` | Ensure space for one append. Pay 1 and, if growing, one per copied word. On failure pay 2 including the return. Reserve at most once, before edits. |
| `for digit in a { ... }` | Visit initialized words from low index to high. Pay 1 for setup and 1 plus the body cost per visit. A loop borrows one element at a time and may return early. |
| `for i in 0 .. len(a) / 2 { ... }` | Visit indices below half the length. Omit the divisor to visit all indices. Nest counted loops and bounded visits in either order. Pay 3 once, then the body cost plus 2 per visit including advance or break. [Address rules](Resources.md#walking-an-array-by-index) |
| `load a[i] into x;` or `store a[i] x;` | Inside an indexed loop, pay one per address expression node and one for access. A store also pays for its word expression. |
| `swap a[2*i] a[2*i+1];` | Exchange two initialized words in an indexed loop. Pay for both addresses plus four steps. |
| `repeat len(a) prove { amortize pos by 2; } { ... }` | [Charge for cursor progress](Resources.md#amortized-visits) in a loop without nested visits. |
| `repeat len(a) { ... }` | Choose positions with checked word probes. Stop with `break;` or spend another available visit with `next;`. A literal or `bits(len(a))` can also bound visits. Nest another `repeat` to scan with the outer checked addresses in scope. [Charges and exhaustion](Resources.md#bounded-visits) |
| `descend i in a { ... }` | Start at the root if present. Pay 2 plus at most `bits(n)` visits. Each path ends in `break;` or `next child;`. |
| `if index child = 2*i + 1 { ... } else { ... }` | Inside a descent, pay for the address, one test and the chosen arm. Only the first arm can use the new index. |
| `ascend i in a { ... }` | Start at the last initialized word. A successful parent test at least halves the one-based position. |
| `for end in reverse 1 .. len(a) { ... }` | Edit the active window and finish each iteration with a fixed call on `a[0 .. end]`. See [prefix loans](Resources.md#shrinking-prefixes). |
| `set name = expr;` | Assign a local word, a word parameter or a mutable element. Pay one step per literal, variable read and binary operation, plus one step for the write. |
| `call f(buf, expr);` | Reborrow the array outside of a loop. Pay for argument expressions, one invocation step and the work of the child. The checker uses its exported bound. |
| `call f(buf, expr) into w;` | Bind the returned word to an existing local or parameter for one extra step. Evaluate arguments before overwriting the destination. |
| `mac digit factor carry;` | Pay 1 to compute `digit * factor + carry`. Write the low word to the current element and the high word to the carry parameter. Use distinct factor and carry parameters. |
| `if value > limit { set value = limit; }` | In a single-array function, fixed edit with readers or element scan, pay for the condition, one branch and the chosen arm. An optional `else` supplies the zero case. A computed early return can precede a reservation. |
| `if carry == 0 { return; }` | Pay 1 to test a word against a literal. On equality pay 1 more and return from the function. |
| `push a carry;` | Pay the expression cost (1 for a single word) and consume the reserved slot. The fixed-length continuation sees the new length. |
| `return call f(buf, expr);` | Forward a word or refusal. Pay for argument expressions, one invocation, one return and the child body. |
| `return;` | Pay 1 and return from the function. Put it last in its block. |

With `returns word`, every successful path must return a word. A return costs the expression plus one step. A loop can run zero times, so an unconditional return inside it still needs a fallback after it. The refusal path of `try reserve` leaves the owner unchanged and returns no value. Use `into` for a fixed-length helper or `return call` to forward a result. A helper that can grow the array may be forwarded only before any edits. Pool calls display it in the trace and may route it to storage with `then push` or `then word`. [Word results and early exits](Resources.md#word-results-and-early-exits)

Pool, array and [owning word expressions](Ownership.md#scalar-expressions) support `min(x, y)`, parentheses, `+`, `-`, `*`, `/` and `%` at the usual precedence. Each intermediate result wraps modulo 2³². Division rounds down, `x / 0` is zero and `x % 0` is `x`. A word must fit in 32 bits. Pool and owning expressions also allow exact counts before clipping or positive literal division. Comparisons `==`, `!=`, `<`, `<=`, `>`, `>=` have lower precedence than arithmetic and yield zero or one. They compare unsigned words. `select(test, yes, no)` yields `yes` for any nonzero test and `no` otherwise. The cost includes all three operands and one selection tick. Terminal arithmetic uses natural numbers and saturating subtraction.

In the borrow example, a scratch array blocks a resize. The failed call returns 11 unused steps. Its fallback drops the scratch array and retries before the next draw. The final increment returns early once the carry clears. [Program](../examples/borrow.v) · [Saved trace](../examples/borrow.out)

```sh
lake exe v check examples/borrow.v
lake exe v trace examples/borrow.v
```

### Passing results between calls

The [score tally](../examples/library/tally.v) reads a threshold from a rules array and sends it to a second routine. A successful loan ends before any result delivery or nested call. A named pool result stays live until explicitly consumed or dropped.

```v
call first(rules, 0) then word minimum {
  if minimum == 0 { set minimum = 1; } else {};
  call tally(report, home, away, word minimum, 0) then {
    set status = 1;
  } else {
    set status = 2;
  };
  drop minimum;
};
```

The tally ends its two-input loop with `commit report(count, points);`. This replaces the first two initialized words and preserves the match identifier at index two. An inferred call on a shorter report refuses for two body steps before scanning either input. See [word flow and report delivery](Resources.md#pool-words-and-call-exits).

Inside an owning function, name the owners with `owners (journal, index);` and use [`borrow journal.appendRecord(item) then word check { ... } else { ... };`](Ownership.md#using-a-word-only-on-success) for the same decision. The local word occupies the caller’s frame and expires at the end of the success block. There is no pool handle to drop. The [sample capture library](Ownership.md#returning-a-word-from-a-stream) uses the same syntax to borrow a pair, then writes a checksum to a third array.

## Language

This grammar covers the main forms. See [ownership](Ownership.md#ownership-proof-clauses) for additional proof clauses, [modularity](Modularity.md#what-crosses-the-boundary) for contract calls and [the parser](../V/Parser) for all accepted syntax.

A file may end with one pool or one [terminal](Terminal.md#syntax). `check` validates the whole file. `run` executes a top-level register function. `price` accepts register and array functions. A name shared by both is a duplicate declaration. Pool-local functions participate in pool preflight and appear in `check` and `trace`. Use `trace` for a pool and `play` for a terminal.

```text
file        ::= declaration+ | declaration* (pool | terminal)
library     ::= import* [exports] (wordfn | owndecl | arrayfn)*
exports     ::= "export" name ("," name)* ";"
import      ::= "use" quoted-relative-vlib-path ";"
pool        ::= "pool" "steps" natural "cells" natural "slots" natural
                "frames" natural "{" import* (wordfn | owndecl | arrayfn)* (operation ";")* "}"
operation   ::= "draw" natural | "release" natural | "burn" natural
              | "queue" name | "array" name | "push" name wordexpr | "pop" name
              | "read" name natural | "write" name natural natural
              | "muladd" name natural natural | "move" name name | "drop" name
              | "spawn" name name "(" natural "," (natural | "pop" name) ")"
              | "grant" name natural | "dispatch" name | "cancel" name
              | "let" shape "=" "call" name "(" owninput ("," poolarg)* ")"
              | ("word" | "set") name "=" count
              | "if" count "==" natural poolblock "else" poolblock
              | "call" name "(" name ("," name)* ("," poolarg)* ")"
                ("then" (poolblock | (("push" | "word") name poolblock?)))?
                ("else" poolblock)?
poolblock   ::= "{" (operation ";")* "}"
poolarg     ::= natural | "word" name
count       ::= countatom ("/" positive)*
countatom   ::= natural | name | "len" "(" name ")" | "(" count ")"
              | "min" "(" count "," count ")"
shape       ::= name | "(" shape "," shape ")"
owninput    ::= shape ("," shape)?
owndecl     ::= ("linear" | "exits") name "{" (name "(" owninput ")" ";")+ "}"
              | "own" "fn" name "(" owninput ("," "word" name)* ")" "returns" shape
                ("prove" "{" hint+ "}")? ownblock
hint        ::= ("when" name "==" ownarg)? cap ("," cap)* ";"
              | "when" name "==" ownarg "infer" ";"
              | "progress" "with" expression "free_cells" ";"
              | "on" name cap ("," cap)* ";"
              | ("on" name)? "spare" ">=" ownarg ";"
cap         ::= ("grant" | "extra_cells" | "net_debit" | "growth") "<=" expression
              | "frames" "<=" natural
ownarg      ::= name | natural
ownblock    ::= "{" ownstmt* "}"
ownstmt     ::= ("reserve" ownarg | "fill" ownarg | "cancel" | "start") ";"
              | "advance" name "=" wordexpr ";"
              | "wrap" name "." name ";"
              | "reorder" shape "to" shape ";"
              | "save" ownarg ";" | "take" name ";"
              | "call" "contract"? name "(" (ownarg ("," ownarg)*)? ")" ";"
              | "borrow" (("first" | "second") ".")* name "(" (ownarg ("," ownarg)*)? ")"
                ("into" name | "then" "word" name ownblock "else" ownblock)? ";"
              | "word" name "=" count ";"
              | "if" ownarg "==" "0" ownblock "else" ownblock
              | "scratch" ownblock "else" ownblock
              | "commit" "(" ownarg ("," ownarg)* ")" ";"
              | ("first" | "second") ownblock
              | "match" ("first" | "second")? "{" (name ownblock)+ "}"
wordfn      ::= "fn" name "(" ("word" name ("," "word" name)*)? ")" "returns" "word"
                "steps" ("infer" | "at_most" natural) "{" local* "return" wordexpr ";" "}"
arrayfn     ::= head ("infer" | "at_most" expression) "{" local* arraystmt* "}"
              | "contract" head "at_most" expression "frames" natural
                "append" "capped" name "on" "full" "steps" "at_most" natural "=" name ";"
head        ::= "fn" name "(" "mut" "array" name ("," "array" name)* ("," "word" name)* ")"
                ("returns" "word")? "steps"
local       ::= "let" binding | "state" name "{" binding* "}"
binding     ::= name "=" wordexpr ";"
wordref     ::= name ("." name)?
child       ::= "call" name "(" name ("," wordexpr)* ")"
emit        ::= "emit" name wordexpr ";"
arraystmt   ::= "try" "reserve" name "else" "return" ";"
              | counted | "repeat" visitlimit visitproof? visitblock
              | "partition" name "in" name "while" wordexpr "into" wordref ";"
              | "if" wordprobe editblock ("else" editblock)?
              | "try" child ("into" wordref)? "else" "return" ";"
              | "for" name "in" name "," name "in" name "prefer" wordexpr "as" name "{" arraystmt* "}"
              | "commit" name "(" wordexpr ("," wordexpr)* ")" ";"
              | "for" name "in" name "{" arraystmt* "}" | "mac" name wordref wordref ";"
              | "if" "len" "(" name ")" "<" name "{" child ";" "}" "else" "{" child ";" "}"
              | "if" wordexpr "{" arraystmt* "}" ("else" "{" arraystmt* "}")?
              | "set" wordref "=" wordexpr ";" | emit
              | child ("into" wordref)? ";" | "return" child ";"
              | "push" name wordexpr ";" | "return" wordexpr? ";"
visitlimit  ::= natural | "len" "(" name ")" | "bits" "(" "len" "(" name ")" ")"
wordprobe   ::= "index" name "=" wordexpr "in" name
editblock   ::= "{" (slotstmt | counted | "repeat" visitlimit visitblock
                  | "if" (wordexpr | wordprobe) editblock ("else" editblock)?)* "}"
visitproof  ::= "prove" "{" "amortize" wordref "by" natural ";" "}"
counted     ::= "for" name "in" "0" ".." "len" "(" name ")" ("/" natural)? visitblock
visitblock  ::= "{" (slotstmt | counted | "repeat" visitlimit visitblock
                  | "if" (wordexpr | wordprobe) visitblock ("else" visitblock)?)*
                ("break" ";" | "next" ";")? "}"
assign      ::= "set" wordref "=" wordexpr ";"
slot        ::= name "[" address "]"
address     ::= indexterm (("+" | "-") indexterm)*
indexterm   ::= indexatom ("*" indexatom)*
indexatom   ::= name | natural | "len" "(" name ")" | "(" address ")"
slotstmt    ::= assign | "load" slot "into" wordref ";" | "store" slot wordexpr ";"
              | "swap" slot slot ";" | child ("into" wordref)? ";"
wordexpr    ::= wordsum (("==" | "!=" | "<" | "<=" | ">" | ">=") wordsum)?
wordsum     ::= wordproduct (("+" | "-") wordproduct)*
wordproduct ::= wordatom (("*" | "/" | "%") wordatom)*
wordatom    ::= natural | wordref | "(" wordexpr ")"
              | name "(" (wordexpr ("," wordexpr)*)? ")"
              | "select" "(" wordexpr "," wordexpr "," wordexpr ")"
declaration ::= "fn" name "(" "n" ")" "steps" contract ("frames" natural)?
                ("spent" cases)? block
contract    ::= "infer" | "exact" budget | "at_most" budget
budget      ::= expression | cases
cases       ::= "ifzero" "(" expression "," expression ")"
block       ::= "{" command* "}"
command     ::= "inc" ";" | "dec" ";" | "call" name ";" | "repeat" "n" block
              | "ifzero" block "else" block
expression  ::= product ("+" product)*
product     ::= atom ("*" atom)*
atom        ::= natural | "n" | "bits" "(" "n" ("+" natural)? ")" | "(" expression ")"
```

Names begin with a letter or underscore and may contain digits after the first character. Natural literals use decimal digits. A `//` comment runs to the end of its line.

| Command | Step cost |
| --- | --- |
| Empty block | 0 |
| `inc;` or `dec;` | 1. Decrementing zero leaves the register at zero. |
| `call name;` | 1 plus the callee's exported cost when checking. At runtime it pays 1 plus the steps the callee executes. |
| `repeat n { ... }` | 1 for setup and 1 plus the body cost per iteration. |
| `ifzero { ... } else { ... }` | 1 for testing the current register, plus the selected branch's cost. |

A budget of `ifzero(Z,P)` uses `Z` when the register is zero on entry to the function and `P` when it is positive. For example, the following function takes two steps from zero and one step from a positive register.

```text
fn ensurePositive(n) steps exact ifzero(2, 1) frames 0 {
  ifzero { inc; } else {}
}
```

`infer` exports an exact step cost when the analysis establishes one. When the checker cannot determine the register shape at a point where costs differ, it can take the coefficientwise maximum of the possible costs and export an upper bound. An `at_most` declaration gives callers only an entry upper bound unless a separate receipt is requested. Using an opaque cost can prevent acceptance of an `exact` contract for the caller.

Each active call occupies one frame until it returns. The top-level invocation uses zero frames, and nested calls add to the peak. Sequential commands, branches, and loop iterations reuse capacity. The optional `frames K` declaration checks that the function's inferred peak fits within `K`. The optional capacity on `run` limits the frames available while executing the source.

The `register {zero -> ..., positive -> ...}` suffix of `check` reports what callers know about the returned register for each input class. A cost declaration can hide the exact bill while retaining these result facts. They are inferred and cannot yet be pinned in a source declaration.

### Receipts

The optional `spent ifzero(Z,P)` clause asserts an inferred exact receipt after the optional frame clause. The entry budget uses the initial register to determine how much fuel is sufficient. The receipt uses the returned register to determine how many steps were spent. A zero result selects `Z`, and a positive result selects `P`.

`steps infer` can synthesize a receipt even when its entry step prices are upper bounds. A `steps at_most` declaration hides the inferred receipt by default. Adding a `spent` clause asks the checker to prove that receipt separately and export it. When a receipt supplies information beyond a uniform exact cost, `check` appends `spent ifzero(Z, P)` to the declaration's summary.

[examples/receipt.v](../examples/receipt.v) decrements the register and then tests it. If the register is zero after the decrement, `settle` returns zero after two steps. Otherwise it increments twice and returns a positive register after four steps. A positive input can lead to either result, so its entry budget is four steps and its receipt gives the exact charge for the result it returns. The inferred receipt for `forward` includes the call's one-step charge.

`unequal` combines the same receipt with a shorter zero branch. Its possible totals are five and six. The direct implementation therefore fits a six-step budget, even though neither total alone is an exact cost for every input.

`balance` calls `settle` and branches on the result. The call costs three steps if it returns zero and five steps if it returns a positive register. The branch costs three steps from zero and one step from a positive register, including the test. The checker combines each call cost with its matching branch cost and proves that both paths take exactly six steps. Inlining removes the call step and its frame, giving an exact target cost of five steps with zero frames.

```console
$ lake exe v check examples/receipt.v
settle(n) steps at_most ifzero(2, 4) frames 0 spent ifzero(2, 4) register {zero -> zero, positive -> unknown}
forward(n) steps at_most ifzero(3, 5) frames 1 spent ifzero(3, 5) register {zero -> zero, positive -> unknown}
balance(n) steps exact 6 frames 1 register {zero -> positive, positive -> positive}
unequal(n) steps at_most ifzero(5, 6) frames 1 register {zero -> positive, positive -> positive}
$ lake exe v run examples/receipt.v settle 0 1 4
register = 0, fuel remaining = 2
$ lake exe v run examples/receipt.v settle 0 2 4
register = 3, fuel remaining = 0
$ lake exe v price examples/receipt.v balance inline 5 0
balance(n) target steps exact 5 frames 0 (inline)
target budget at_most 5 verified
target frame budget 0 verified
```

## Return an owner with unfinished work

The [ticket library](../examples/library/tickets.vlib) defines an opaque `linear Ticket` and publishes two outcomes with `exits Attempt { Ready(Ticket); Refused(array); }`. Only the library can construct either outcome. A [client](../examples/tickets.v) can choose a continuation for each one.

```text
own fn record(Attempt, word x) returns array {
  match {
    Ready { call commit(x); }
    Refused {}
  }
}
```

In a pool, `let older = call begin(a, 2);` consumes the array handle `a`. A later `let a = call record(older, 5);` consumes the result and returns an ordinary array. Pending writes own their credits until completion or cancellation. The checker rejects a second use of either consumed handle, missing match arms and unresolved owners at pool exit.

```sh
lake exe v check examples/library/tickets.vlib
lake exe v trace examples/tickets.v
lake exe v trace examples/library/tickets-retry.v
lake exe v trace examples/library/padding.v
lake exe v check examples/library/ticket-routing.v
```

The checker follows tags across calls and publishes resource bounds for each public input and result case. The [retry client](../examples/library/tickets-retry.v) can use the first refusal's refund to fund a smaller request. At capacity one and width four, [flow inference](Ownership.md#how-control-flow-changes-a-price) reduces its grant bound from 30 to 18 credits and its storage bound from 21 to five extra cells.

### Saving state between calls

An owning function can use `save value;` to attach a linear word cell to its current owner. A later `take name;` consumes the cell and binds a local word. The stored credit pays for that read. The [library walk](../examples/library/word-walk.vlib) and [segmented delta encoder](../examples/library/segmented-delta.vlib) reuse the same space on every advance. See [word storage and cleanup](Ownership.md#saving-words-across-calls) for the checked contracts.

```sh
lake exe v trace-index examples/library/segmented-delta.v
lake exe v funding examples/library/shortlist.v
```

`trace-index` adds diagnostic events on standard error for pool calls to owned functions and for evaluated indexed loads, stores and swap operands. Ordinary pool receipts stay on standard output. A reader load includes its formal name, as in `load offsets 0`. Destination accesses retain the short form, as in `store 0`. It covers the checked index operations only. Other array instructions such as scans and built-in walks have no index events.

[Funding](Funding.md) reports the minimum opening draw for an admitted pool with subsequent draws and releases fixed. It identifies the first transfer that would fail one credit below that minimum. A call can require more credit at entry than it eventually spends.

### Pairing owners and resuming a walk

The [stereo library](../examples/library/duplex.vlib) acquires two arrays. If the second reservation fails, it cancels the first and returns both arrays. Each `first` or `second` block acts on just that component. A `match second` exposes the second outcome to each arm while keeping the first owner available for cleanup.

```v
let block = call reserveStereo(left, right, 2);
let (left, right) = call recordStereo(block, 5, 7);
```

The [lighting controller](../examples/library/lights.vlib) holds two paused traversals inside one opaque value. Each `pulse` visits at most one lamp per strip. The controller can stop between pulses, returning both buffers with all completed edits. The waiting positions cost one cell and one cleanup credit each. No frame or scheduler slot stays occupied while waiting.

```sh
lake exe v trace examples/library/duplex.v
lake exe v trace examples/library/lights.v
```

See [ownership products](Ownership.md#paired-owners) and [resumable walks](Ownership.md#resumable-walks) for the resource rules.

An owned function can publish a conditional price with `prove { when count == 0 infer; }`. The [padding example](../examples/library/padding.v) needs three frames in general and two at zero. Pool preflight uses known arguments and input tags, so a concrete zero call fits in two frames even without the clause. Explicit resource caps in a `prove` block are checked at link time. [Ownership proof clauses](Ownership.md#ownership-proof-clauses)

### Lending a buffer to another library

An ownership function can call a borrowed array helper on the current buffer. The [stereo codec](../examples/library/stereo-codec.vlib) imports the ordinary single-channel codec and checks this bound for both channels together.

```v
own fn encodeStereo(array, array, word leftBase, word rightBase) returns StereoPacket
prove { grant <= 9*capacity + 10, extra_cells <= 0, frames <= 2; } {
  owners (leftChannel, rightChannel);
  focus leftChannel { borrow encode(leftBase); }
  focus rightChannel { borrow encode(rightBase); }
  wrap StereoPacket.Deltas;
}
```

In the pool, `let packet = call encodeStereo(left, right, word leftBase, 6);` reads a live word for one step. The two arrays move into the packet. The word remains available.

A fixed-length helper declared `returns word` can deliver the edited array and one scalar in the same call. The [checksum library](../examples/library/checksum-repair.vlib) reads the residual once and corrects the first field only if necessary.

```v
own fn repairChecksum(array, word target) returns array
prove { grant <= 5*capacity + 17, extra_cells <= 0, frames <= 2; } {
  borrow checksumResidual(target) into residual;
  if residual == 0 {} else {
    borrow adjustChecksum(residual);
  }
}
```

The [first repair](../examples/library/checksum-repair.out) takes 32 steps. The same call on the corrected packet takes 23. Binding the result costs one step. The immutable word lasts until the end of the current block. The [signal review](../examples/library/signal-review.vlib) uses such a word to choose a private tag that survives until delivery or cancellation.

For a [fixed edit with readers](Language.md#fixed-edits-with-readers), lend a product with the destination first. For instance, `borrow gather() into written;` expects `(array, (array, array))` and returns that product with the same capacities. The two readers keep every word. [Split runs](../examples/library/split-runs.vlib) uses `reorder` between loans to change which of two owners is writable.

If the helper can grow the array, `borrow` returns a [fallible loan](Ownership.md#growing-array-loans). Match `ok` or `full` to recover the array, or pass the loan to another function. The [ingestion client](../examples/library/ingest.v) keeps a packet pending on refusal, frees a decode buffer and retries. [Compare the four call paths](Interactions.md#following-a-refusal-across-calls).

A [stream loan](Ownership.md#stream-loans) lends a destination and a shared reader. Match `ok` or `full` to recover both. The [log policy](../examples/library/log-policy.vlib) uses the first refusal's refund to try a smaller output inside the same function.

The [contract version](../examples/library/contract-log.vlib) puts the stream behind a public price. Its retry calls a second ownership function that borrows the stream. Each caller can spend the guaranteed refund immediately. The trace returns any additional savings at settlement. Three implementations pass the same 107-step budget and finish in 70, 68 and 74 steps. [Nested call rules](Ownership.md#nested-calls-through-a-contract)

```sh
lake exe v check examples/library/stereo-codec.vlib
lake exe v trace examples/library/relay.v
lake exe v trace examples/library/log-policy.v
lake exe v trace examples/library/contract-log.v
```

### Keeping temporary storage inside the library

The [parcel client](../examples/library/parcel-audit.v) can pass its two arrays straight to the library. The returned tag tells the caller whether the report is ready, too short, or which shortlist failed to fit. Every exit gives back both owners.

```v
let result = call auditWeights(weights, report, 3, 10);
let (weights, report) = call unpackParcel(result);
```

Inside [auditWeights](../examples/library/parcel-audit.vlib), `word count = min(k, len(first) / 2);` snapshots the number of pairs. When `count == 0`, `second { commit(0, 0); }` writes the two report fields if they exist. Otherwise two nested `scratch` blocks supply empty arrays for the selectors. The [job preview](../examples/library/preview.vlib) uses one such block to compute completion times without retaining the sorted jobs. See [local words and scratch storage](Ownership.md#local-words-and-scratch-storage) for the scope and costs.

```sh
lake exe v trace examples/library/parcel-audit.v
lake exe v trace examples/library/preview.v
```

### Combining two readers into one report

The [audit library](../examples/library/audit.vlib) selects the lightest parcels, then lends the same weights to the heaviest selector. It names the current owners locally to rearrange them in one step.

```v
reorder ((low, weights), (high, report)) to ((high, weights), (low, report));
owners (highScan, lowAndReport);
focus highScan { borrow largest(count); }
```

Each name must occur once on each side. After both selections, the library groups the arrays as `((report, (low, high)), weights)` and calls the [report function](../examples/library/parcel-report.vlib) on the first component.

```v
own fn summarize(array, (array, array), word tolerance) returns commit {
  borrow audit_scan(tolerance);
}
```

Both `ok` and `short` return the report and both readers. A short report retains all its words. The [heartbeat monitor](../examples/library/heartbeat.v) uses the same rule to replace four fields while retaining a station identifier. See [report loans](Ownership.md#report-loans).

```sh
lake exe v check examples/library/audit.vlib
lake exe v trace examples/library/audit.v
lake exe v trace examples/library/heartbeat.v
```

### Quadratic time bounds

The [job ranking library](../examples/library/ranked.vlib) tries to report the longest jobs. When that allocation fails, it uses the promised refund to request a shorter list of the quickest jobs. V infers the following cap for the whole operation. Writing it down makes the linker reject a costlier implementation.

```v
prove { grant <= 77*capacity*capacity + 113*capacity + 19, extra_cells <= capacity, frames <= 5; }
```

The [forecast library](../examples/library/forecast.vlib) first grows the input by a caller-supplied count, then ranks the jobs. It needs no proof clauses. Its [inferred grant](Ownership.md#quadratic-time-after-growth) includes the product of starting capacity and count.

```sh
lake exe v check examples/library/forecast.vlib
lake exe v trace examples/library/ranked.v
lake exe v trace examples/library/forecast.v
```

## Scope

Word arrays are pool-owned storage. Function registers and size parameters, queue elements, and terminal arithmetic continue to use Lean natural numbers.

Register functions share the register and the same `n` across calls. Calls target earlier declarations, so recursion and forward calls are unavailable. The [bound search](Design.md#searching-for-a-bound-proof) proves inequalities such as `n ≤ n*n` by splitting small sizes from the remaining polynomial. It distinguishes a concrete size where the estimate exceeds the limit from a proof it could not find.

## Further reading

Start with [how V features compose](Interactions.md) for a worked call and the rules for ownership, refusal and refunds. Array functions use 32-bit words and measure input size by the sum of initialized array lengths. Register functions operate on a natural-number register with a natural size parameter and can price calls by the register's initial or final state.

Follow the [roadmap](Roadmap.md) for current work, open proof obligations and acceptance tests. Heap and insertion selection share a checked resource contract. The [parcel audit](../examples/library/parcel-audit.v) takes weights, a report, a pair limit and a tolerance. Its library computes the pair count and manages both work arrays. With a zero limit the checker proves a 17-step grant, one frame and zero additional cells.

[Resource flow through sums and products](ResourceFlow.md) explains how the checker keeps exit prices through nested matches, how time and space share a composition rule, and which resources need separate accounting.

An owning function can promise `on Ready spare first >= width;`. This means its first output array on that exit has room for another `width` words even if no free pool cells remain. The [sample capture client](../examples/library/variable-retry.v) uses the same parameter across calls to an opaque ticket library. [How a bound crosses a call](ResourceFlow.md#how-a-bound-crosses-a-call) explains how the checker also uses these bounds to rule out branches and reduce frame requirements.

A library can name a [resource measure on an opaque owner](Ownership.md#named-measures-on-opaque-owners). The [booking library](../examples/library/booking.vlib) promises `on Ready measure width >= width;` when issuing a ticket and `spare >= input.width;` when cancelling it. The [adapter](../examples/library/prepare.vlib) composes these guarantees so the [caller](../examples/library/booking.v) can prove its retry fits without seeing the ticket type.

Use [`call contract`](Modularity.md) to check a caller against a provider's declared resource guarantees. A provider can bound how many credits remain spent or held (`net_debit`) and how many extra cells stay allocated (`growth`). The [two-audit client](../examples/library/recheck.vlib) uses this to reuse scratch space. Ordinary calls use linked estimates. The [portable client](../examples/library/portable-retry.v) works with two providers and relies only on their shared contract at the capture call.

[Composing a funded caller](Modularity.md#composing-a-funded-caller) explains when Lean proves that the caller's original budget still suffices after replacing a provider. The [audited reports client](../trials/08-reports/attempt/client.vlib) exercises the rule through nested calls on two arrays. Either provider can refuse an allocation and charge for the attempt.

For each owning function, [the compiler proves](Modularity.md#what-the-compiler-proves) how many free cells suffice to return a result with the estimated grant and frames. Publish `progress with 2 free_cells;` to let a contract caller rely on that allowance across provider changes. The [block encoder](../examples/library/delta-block.v) opens a session with two cells and advances it four times in a full pool. The [pool retry example](Modularity.md#why-the-rest-of-the-pool-needs-checking) shows why a provider change can still affect later calls. Studies of [future requests and computational economy](../experimental/README.md) run separately.

## Project files

- [Design notes](Design.md) describe the model, checking rules, and proof boundaries.
- [Resource accounting](Resources.md) describes pool credit, storage capacity, and task settlement.
- [Research directions](Research.md) record prior work and proposals for extending V.
- [V/Parser.lean](../V/Parser.lean) exposes the source parsers. The [grammar modules](../V/Parser) build register, pool and terminal syntax using common token and block parsers. See the [compiler review](Review.md#compiler-structure) for the boundaries between parsing, linking and checking.
- [V/Polynomial.lean](../V/Polynomial.lean) normalizes cost expressions and proves the comparison rule sound.
- [V/Cases.lean](../V/Cases.lean) and [V/Summary.lean](../V/Summary.lean) track register-sensitive step costs and frame bounds.
- [V/Receipt.lean](../V/Receipt.lean) tracks exact step costs by the returned register.
- [V/Checker.lean](../V/Checker.lean) checks contracts and resolves calls.
- [V/Machine.lean](../V/Machine.lean) proves fuel behavior. [V/Stack.lean](../V/Stack.lean) implements execution with a frame limit.
- [V/Hoare.lean](../V/Hoare.lean) gives Hoare rules for fuel and proves the guarantees for checked summaries.
- [V/Lowering.lean](../V/Lowering.lean) defines effect-preserving backend lowering and proves its target budget guarantees.
- [V/BoundSearch.lean](../V/BoundSearch.lean) verifies polynomial upper bounds for register and array functions.
- [V/Sharing.lean](../V/Sharing.lean) prices candidate lowerings using shared source proofs and cached target summaries.
- [V/Examples.lean](../V/Examples.lean) provides a worked Hoare proof and a backend with different primitive costs.
- [V/PoolSyntax.lean](../V/PoolSyntax.lean) defines the pool commands. [V/Pool.lean](../V/Pool.lean) checks and traces pool ledgers.
- [V/LinearTypes.lean](../V/LinearTypes.lean) resolves names, private constructors and measure projections. [V/LinearChecker.lean](../V/LinearChecker.lean) elaborates owned calls and matches. [V/LinearLoanElaboration.lean](../V/LinearLoanElaboration.lean) checks helper calls and prepares the branches that receive their results. [V/Linear.lean](../V/Linear.lean) certifies their [flow summaries](../V/LinearFlow.lean) and [V/LinearTransfer.lean](../V/LinearTransfer.lean) integrates them with the pool.
- [V/Transfer.lean](../V/Transfer.lean) quotes operations and accounts for their resource transfers.
- [V/Buffer.lean](../V/Buffer.lean) implements word arrays and proves limb arithmetic and resize accounting properties.
- [V/Library.lean](../V/Library.lean) resolves relative library imports and checks dependency visibility.
- [V/ArrayChecker.lean](../V/ArrayChecker.lean) checks array statements. [V/ArrayRoutine.lean](../V/ArrayRoutine.lean) selects and publishes checked bounds.
- [V/Local.lean](../V/Local.lean) accounts for private words and [V/Continuation.lean](../V/Continuation.lean) prices work after a growing child.
- [V/Partition.lean](../V/Partition.lean) proves the binary search invariant and probe bound.
- [V/IndexProof.lean](../V/IndexProof.lean) checks addresses. [V/IndexLoop.lean](../V/IndexLoop.lean) proves indexed loop costs and [V/ReverseProof.lean](../V/ReverseProof.lean) proves the result of reversal.
- [V/Scan.lean](../V/Scan.lean) bounds work for explicit visit limits and proves agreement with a list of positions. [V/Traversal.lean](../V/Traversal.lean) proves completion under a halving measure. [V/Descent.lean](../V/Descent.lean) bounds path length. [V/IndexPath.lean](../V/IndexPath.lean) checks branch costs and [V/IndexChecker.lean](../V/IndexChecker.lean) scopes successor indices.
- [V/Reservation.lean](../V/Reservation.lean) proves concrete length quotes. [V/VisitSum.lean](../V/VisitSum.lean) proves closed forms for affine and logarithmic costs.
- [V/Batch.lean](../V/Batch.lean) checks repeated helper calls with one capacity reservation for the entire input. [V/BatchFinish.lean](../V/BatchFinish.lean) composes the final pass and [V/SelectionBound.lean](../V/SelectionBound.lean) bounds capped selection work.
- [V/Visit.lean](../V/Visit.lean) proves that a prepared visit agrees with a standalone helper call.
- [V/StreamContract.lean](../V/StreamContract.lean) checks capped interfaces and [V/Substitution.lean](../V/Substitution.lean) proves their resource receipts independent of the provider.
- [V/Stream.lean](../V/Stream.lean) proves output growth, dry-pass agreement and amortized work bounds for multi-array calls.
- [V/ArrayPricing.lean](../V/ArrayPricing.lean) checks direct and inline library prices against step and frame limits.
- [V/ArrayLoop.lean](../V/ArrayLoop.lean) proves scan costs. [V/Borrow.lean](../V/Borrow.lean) handles loans, reservations, results and refunds.
- [V/Queue.lean](../V/Queue.lean) accounts for queue reversal work. [V/Job.lean](../V/Job.lean) runs jobs with bounded fuel and frames. [V/Allocator.lean](../V/Allocator.lean) tracks pool capacity.
- [V/TerminalSyntax.lean](../V/TerminalSyntax.lean) defines terminal programs. [V/Turn.lean](../V/Turn.lean) proves block bounds and [V/Terminal.lean](../V/Terminal.lean) checks and executes sessions.
- [Workloads.lean](../Workloads.lean) checks the example suite and [tests/cli.sh](../tests/cli.sh) exercises the command-line interface.
- [Main.lean](../Main.lean) connects the parser, checker, and machine to the CLI. [Tests.lean](../Tests.lean) runs the [Lean suites](../TestSuite), [example workloads](../Workloads.lean) and [CLI tests](../tests/cli.sh).
