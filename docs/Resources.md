# Who supplies the work?

A thread needs somewhere to keep its state, permission to spend resources, and a scheduler that actually lets it run. V models these separately. It can prove that a selected job has everything it needs to finish. A claim about when it gets selected would need a scheduler contract.

Try [the task example](../examples/tasks.v) with `lake exe v trace examples/tasks.v`. In this example the worker is created, funded, and finally dispatched.

| Command | What changes | What the pool can rely on |
| --- | --- | --- |
| `spawn job worker(3, 4)` | One slot is occupied and one setup step is spent | A pending job exists with zero private credits |
| `grant job 13` | Thirteen credits move to that job and one step is spent | The job can pay its twelve-step entry bound |
| `dispatch job` | One administrative step is spent, then the worker runs with its grant | The slot returns, the result agrees with the function, and at least one private credit returns |
| `cancel job` instead of dispatch | One step is spent on cleanup | The slot and all thirteen credits return without invoking the body |

The worker actually spends ten, so three credits come back at dispatch. The complete pool spends thirteen including the three administrative steps. A later command can rely on the one guaranteed refund during checking. The two extra credits appear in the trace. The checker conservatively rejects a program that needs those extra credits to be safe.

## Supply, transfer and consumption

The header fixes a finite host endowment and upper limits on three kinds of reusable capacity. A program starts with no free credits. `draw` moves credits from the host to the program, `release` returns credits to the host, and `burn` permanently retires them. Execution also consumes credits, in a separate work column. The boundary operations are accounting events with zero instruction overhead in this model. There is no command that mints credits.

```text
initial steps = host + free + held + work + burned
held          = queue potential + private job balances + credits held by linear owners
```

The [credit transfer](../V/Credit.lean) describes the liquid balance available at each gate. The [resource flow design](ResourceFlow.md) explains why private balances and additional savings at settlement are tracked separately. The equation holds after every admitted prefix. During preflight, work is an upper bound and free is a lower bound. During execution, any difference moves from reserved work to free credits. The final held balance is zero because all handles must close. A pool can end with unspent free credits, which remain visible to the caller.

A pool is a finite program at the host boundary. Its queue operations, array calls, recovery paths and handle transfers are resolved during preflight. Function calls inside jobs are checked using their existing summaries, and only `trace` executes the jobs. In [the pipeline](../examples/pipeline.v), `spawn first calibrate(2, pop ready);` consumes the oldest queued reading as the new task's initial register. This is a single transfer. It needs two liquid credits, releases one cell and requires one available slot. The first such transfer spends six steps because the queue releases four stored credits for reversal. The second spends two. The resulting tasks still need separate grants. Standalone pop and dispatch results appear only in the trace.

### Timing a borrowed call

An [owned function](Ownership.md#borrowing-an-array-function) checks enough liquid steps for dispatch, operands and the full borrowed grant before entering a helper. At return it can immediately reuse the unspent part. In the [relay trace](../examples/library/relay.out), the pool reads a named word for one step and the ownership call reserves 27. A refused allocation spends five of those 27 and returns 22. After the caller releases a packet, the same call spends all 27. Both attempts preserve the reader. During the successful copy the pool holds 12 cells, including the old destination. These are abstract instruction costs. A deadline would also require a clock and a scheduling guarantee.

## Allocation and ownership

The allocator manages abstract capacity. A named pool word occupies one cell. A live queue occupies one header cell plus one cell per element. A live word array occupies one header cell plus its capacity, even after popping all its elements. A [linear owner](Ownership.md) occupies the cells of its active payload. Products add the footprints of both components. A [paused walk](Ownership.md#resumable-walks) adds a position cell and retains one cleanup credit alongside its buffer. Tags are abstract metadata. Each pending job occupies one task slot. A dispatch uses the job's advertised frame capacity for the duration of its call. The model measures no physical bytes, processor cores, or elapsed time.

All handles share one namespace. The [store](../V/Allocator.lean) carries a proof of name uniqueness. Taking a handle splits its asset from the rest of the store and proves the old name is absent there. A move binds the extracted asset at a fresh destination. There is no operation that copies a live handle. Reusing a name after its lifetime ends creates a new binding. V has no first-class pointers or aliases into that binding.

At every transition, live cell and slot counts must fit the header. Free capacity is the limit minus current occupancy. Dropping a queue or array, popping a queue element, and dispatching or cancelling a job make capacity available to later operations. An array pop keeps its allocation for reuse. [The pool checker](../V/Pool.lean) tracks peak occupancy and peak frame reservations independently. No capacity can be exchanged for computational steps.

## Metering across contexts

What does a quoted step or frame buy? A step pays for an operation of the abstract machine. A frame reserves space for one activation using the conventions below. Cells and slots are counted separately.

| Context | Data and work | Frame convention |
| --- | --- | --- |
| Word helper | Unsigned 32-bit words. Evaluate arguments once, then charge the body, including its return. | Inlined into the caller. |
| Array call | Word elements. The caller funds argument reads, one dispatch and the body grant. A refusal consumes its actual work. | The body includes its own frame. Direct nested calls add depth. |
| Owning call | Words and exact counts with checked conversions. The grant includes dispatch. Fund argument reads separately. | Reserve the estimated depth including the entry frame. A contract call uses the public cap even if this execution takes a shallow branch. |
| Pool | One finite ledger across operations. Queues store naturals, arrays store words. | The driver adds no frame. The reported peak is the largest reservation needed for admission. |
| Register job | Natural-number register. A grant funds the worker. Dispatch spends a separate administrative step. | The job slot holds the root. A leaf can run with zero additional frames. |
| [Terminal](Terminal.md) | Natural-number state persists. The budget resets for each event, including startup. | The handler itself needs zero. Calling a register function needs one plus its frame bound. |

For example, ten separate events squaring a field initially equal to two each cost four steps and leave 2¹⁰²⁴ in the field. A natural-number operation has unit cost even when the host requires many machine instructions. Neither operand size nor formatting output is metered in bytes. [Executable boundary checks](../tests/uniformity.py) include that example and a public 99-frame contract whose caller must reserve 100 frames.

In an array body, `push a next(x);` consumes an already reserved slot. It pays the formula cost, including the operand read that supplies the stored value. A variable or literal costs one. A pool push also covers its own allocation and possible copying. It reads a non-literal expression once before the transfer and adds that charge to the usual push price.

## A queue that owns future work

The [two-stack FIFO](../V/Queue.lean) represents its contents by `front ++ reverse(back)`. Its potential is twice the size of the back stack. After evaluating its operand, a push pays three credits, spends one and stores two. Every successful pop pays one new credit. The proof for a pop establishes

```text
1 + potential before = actual pop work + potential after
```

When the front is empty, transferring k values consumes the 2k credits they carry. After two pushes in [the queue example](../examples/pool.v), the first pop spends five steps with just one step drawn from the free balance. The queue supplies the other four. Moving a queue preserves its potential. Dropping a nonempty queue requires one step per live cell up front and then releases all unused potential. For example, creating a queue, pushing two literals and dropping it requires ten credits at entry. Six are spent. The four held credits return only after the three-step drop has been funded.

## Dynamic arrays and large integers

A [buffer](../V/Buffer.lean) owns an initialized prefix of length `n` within capacity `c`, with a proof that `n ≤ c`. A read or write needs an index below `n`. Pop removes the last initialized word. A move transfers the entire allocation. Array elements are unsigned 32-bit words. A literal outside that range fails checking.

A push into spare capacity costs one step. If the buffer is full, allocate `max(1, 2c)` slots, copy the `n` live words and append one word. The model prices the resize itself at one step and each copy at one. The header survives. The old allocation can be released only after the copy. On top of all other live assets the array needs the following cells.

| Case | During the operation | Afterwards |
| --- | ---: | ---: |
| Spare slot | 1 + c | 1 + c |
| First allocation | 2 | 2 |
| Full, positive capacity | 1 + 3c | 1 + 2c |

[Pool admission](../V/Pool.lean) checks the successor store plus temporary cells and records the maximum over the whole program. The trace prints `cells` for the successor and includes `during` when the operation also needs temporary storage. This is an abstract allocation policy. Lean's own array representation, copy behavior, trace storage and verifier work lie outside it.

### A multiword calculation

Let `B = 2^32`. In `muladd a M A`, treat the first array word as the least significant. Start with carry `A`. Each word costs one abstract multiply-add with a double-width intermediate. For input word `x` and incoming carry `r`, write the low word of `x*M + r` and pass the high word onwards. Both results fit because `(B-1)^2 + (B-1) < B^2`. A nonzero final carry uses one ordinary push. High zero words remain initialized and still cost work on the next pass.

The scan starts with one setup step. Its total work is `1 + n` without a final carry, `2 + n` with a carry and a spare slot, or `3 + 2n` with a carry and growth. The [decimal example](../examples/limbs.v) visits all three growth sizes, then appends its last carry in spare capacity. Its [trace](../examples/limbs.out) uses 28 steps. The 97-bit result fits in five cells including the header, while the peak is seven.

[Buffer.push_amortized](../V/Buffer.lean) proves that the work of a push plus the change in `max(0, 2n - c)` is at most four. Over a sequence of pushes starting empty, this gives at most four steps per push on average. This potential is a proof device. The pool bills the full cost at each operation and holds no spendable credits in an array.

## Returning early with a borrowed array

[The worked example](../examples/borrow.v) implements the multiply-add loop in V. An array function takes an exclusive array loan and zero or more 32-bit words by value. A `for` loop lends it the current word for one iteration. The body can update that word and a local carry using `mac`. The element loan cannot escape, and capacity cannot change while it is live.

The caller must have the advertised number of frames, one call step and the body reservation `B` for the array's entry length and capacity. Let `F` be the caller's free steps and `w` the work executed inside the function. The same rule applies to fallthrough, explicit return and refused reservation.

```text
required before call = 1 + B
returned steps       = B - w
free on continuation = F - 1 - w
```

The trace separates these quantities. Its `reserved`, `spent` and `returned` fields describe the body. The event's `work` also counts the invocation step. Recovery starts with the frame available again.

| Exit | Status | Effect on the array | Body steps |
| --- | --- | --- | --- |
| First guard matches | ok | Original array | 2 |
| First reservation fails | full | Original array, no temporary cells | 2 |
| Guard matches during iteration | ok | Prior writes and any successful growth persist | Work so far plus the guard and return |
| End of function | ok | All writes persist | Work actually executed |

The [borrowed update](../examples/borrow.v) enters with two words and an advertised bound of 13. Its [trace](../examples/borrow.out) shows 18 free steps before the first call. The refused resize costs two steps plus one for invocation, leaving 15. Dropping the scratch array costs one and releases its cells. That leaves exactly 14 steps for a second invocation. There is no intervening draw.

### Scanning from the end

`for item in reverse data { ... }` visits initialized words from last to first in a single mutable array. It shares the [ordinary element scan](../V/ArrayLoop.lean), one-step setup, per-visit cost and early return rule. The cursor changes direction without a second array. The separate `reverse 1 .. len(a)` form visits shrinking prefixes. Input streams, batches and paired cursor loops keep their own traversal orders.

```v
fn latestReading(mut array reference, word fallback) returns word steps infer {
  for item in reverse reference { return item; }
  return fallback;
}
```

The [checker](../V/ArrayChecker.lean) infers four body steps here at any length. In [the intake replay](../trials/07-intake/development/README.md), a conditional return ends the scan after exactly the new tickets. The body grant still covers a full scan. Actual work can be much smaller than the liquid funding needed at entry.

### Limiting a scan

A single mutable array supports a visit limit in either direction. The [alert library](../examples/library/window.vlib) checks the first `count` records and can acknowledge just the three newest.

```v
fn countOpeningAlerts(mut array log, word count) returns word steps infer {
  let alerts = 0;
  for event in log limit count {
    set alerts = alerts + (event == 1);
  }
  return alerts;
}

fn acknowledgeRecentAlerts(mut array log) steps infer {
  for event in reverse log limit 3 {
    set event = select(event == 1, 2, event);
  }
}
```

The limit is a word literal, parameter, local or state field such as `scan.count`. The modifiers `reverse` and `limit` remain legal array names. The loop reads it once at entry. The first visit is at the same end as an ordinary scan. It takes at most `min(length, limit)` visits. Reassigning the word in the loop cannot extend or shorten the scan. Exhaustion continues after the loop, including for zero. A `return` exits the function immediately. Choose this form only when skipping the remaining elements is correct for the algorithm. A loop whose body always continues still stops at the limit.

The [shared cursor](../V/ArrayLoop.lean) proves agreement with the ordinary scan for limits at least as large as the length, no change at zero and preservation of every element outside the selected range. Reading the limit costs one step in addition to the ordinary scan setup. The [cost proof](../V/Limited.lean) bounds the scan itself by `2 + min(length, limit) * (1 + body_bound)`. It charges the continuation separately. The checker does not infer that a conditional return implements a countdown.

For the counter, `check` reports a length ceiling of `7*n + 6` and an additional `with_words` ceiling of `7*count + 6`. Both include initialization and the final return. At length 1,025 the former gives 7,181. A caller requesting five visits can enter with 41 body credits.

```console
$ .lake/build/bin/v quote examples/library/window.vlib countOpeningAlerts direct 1025 2048 --words 5
countOpeningAlerts reserved=41 frames=1 ceiling=7181 (direct)
```

**Composition.** [Frame initialization](../V/ArrayFrame.lean) tracks parameter copies and literals through locals and forwarded calls. A computed initializer that can wrap is conservatively bounded by the largest word. Entry guards preserve the alternative estimate. A preceding assignment, a nonfinal array call or a previous scan can lose it. Later scans still read the actual updated words. Only fixed helpers currently export this refinement. A direct call through an explicit `steps at_most` budget uses that published ceiling. Streams and paired cursors have separate traversal and output growth rules and reject this syntax.

The [entry gate](../V/ArrayRoutine.lean) takes the smaller certified estimate when it knows the words. With a literal limit the ordinary ceiling is constant for the scan and the other estimate accounts for shorter inputs. An [ownership loan](../V/LinearLoan.lean) uses the same concrete gate. Its symbolic summary needs a single debit polynomial, so the [loan checker](../V/LinearLoanElaboration.lean) prefers the estimate with the lower linear length coefficient. The two-pass alert owner publishes a grant of `15*count + 15` independent of capacity. A [client regression](../tests/limited.py) checks that a parameter survives renaming and forwarding and that a caller relying on this grant fails if the provider scans by a different word.

If a time claim fails, the checker can retry using the length ceiling for linked fixed loans. A private count read from another array may be any word. The [line editor](../experimental/rv32/editor.vlib) reads such a count and formats at most one buffer. At width 32 the complete handler verifies with 455 steps even though the count has no public bound below 2³² − 1. [The regression](../tests/limited.py) checks both a void loan and one that returns a word. The retry also applies to suffix trims. It uses one choice throughout the linked derivation, so it can miss a proof that needs different choices at different calls. Contract calls retain their published prices.

### What the checker knows

- `try reserve buf else return;` ensures room for one append. A full buffer needs enough free cells for the whole new allocation. A spare slot needs no additional cells. The reservation happens before the first loop. It can fail even if a later calculation would have produced no carry. A preceding guard can bypass it.
- A refused reservation selects the caller's `else` block. If the call actually fails without a handler, preflight rejects the pool. An insufficient step grant, a missing frame, and an invalid loan are checking errors. None of these selects the fallback.
- An ordinary early return is successful. It keeps completed writes and skips the rest of the loop and function. An unsuccessful reservation or short report guarantees the unchanged owner. The guarantee follows from placement before edits, so no backup copy is needed.
- The checker resolves array and owning calls and checks their names, arities, alias rules, owner patterns and word literals even inside unused success, recovery and conditional blocks. It also checks worker names for both forms of `spawn` throughout nested recovery blocks. Existence of a live word, queue or buffer is required only on the selected path. Pool inputs are closed. Preflight evaluates the functions on these inputs, checks ownership and storage along the path taken and credits the exact refund for ordinary array calls. Dispatched jobs and calls through capped contracts expose only the guaranteed refund during preflight.

The array checker uses the same [search for a polynomial proof](Design.md#searching-for-a-bound-proof) as register functions. The immediate return guards `if x == 0 { return; }`, `if 0 == x { return; }` and `if x != 0 {} else { return; }` use the same instruction. A guard costs one plus the coefficientwise maximum of returning and continuing. A reservation costs one plus the maximum of returning and copying up to `n` words before continuing. An element loop costs at most `1 + n * (1 + body bound)`. The example's `update` infers `3*n + 4` and advertises `3*n + 7`, which direct callers reserve. [Array checker](../V/ArrayChecker.lean)

### Pricing an existing spare slot

An inferred growing function carries a second work bound for entry with `n < capacity`. Its reserve check still costs one step. The spare slot discharges the allocation test and the bound omits copying the initialized words. Local initialization, guards, forwarding and fallible calls with a continuation propagate the spare-slot bound. Pool invocation and concrete single-array quotes use the smaller of the general and spare-slot bounds when entry has a spare slot. A full entry uses the general bound even if a particular call later refuses growth. The pool adds one dispatch step and refunds the unused body reservation. [Program and spare-slot proof](../V/Borrow.lean) · [Entry price](../V/ArrayRoutine.lean) · [Pool invocation](../V/Transfer.lean)

An explicit `steps at_most` contract publishes the same price to all direct callers, including callers that have already supplied a spare slot. For example, an append inferred from a reserve and a push quotes two body steps with spare capacity and four at full length two. Publishing `10*n + 20` quotes 40 in both cases at length two. The inline target re-infers the tighter bound and can omit internal dispatch work. [Spare-slot tests](../Workloads/Spare.lean)

### Composing array functions

A pool or library can import an array library with `use "codec.vlib";`. Paths are relative to the importing file. The [loader](../V/Library.lean) visits each canonical file once, rejects cycles and checks each library against its own dependencies. Names must be unique in the linked program. Functions can call earlier declarations. An array call lends the same array exclusively to the child, so the caller cannot make one while a loop holds a word of that array.

Word arguments are evaluated by value. A child can change its own parameters with `set`. Those changes disappear on return, while writes to the array persist. Arithmetic wraps at each operator modulo `2^32`. Division by zero yields zero and remainder by zero yields the dividend. Each literal, word read and binary operator costs one step. An assignment or nested call costs one more, in addition to the cost of the child body for a call.

Suppose both the argument and body of `call readValue(a, word clean(0));` take a short path. This [example](../tests/expression_work.py) requires 14 free steps at entry. The argument reserves six, dispatch costs one and the array body reserves seven.

| Part | Reserved | Spent | Available to the next operation | Added only at settlement |
| --- | ---: | ---: | ---: | ---: |
| Argument | 6 | 4 | 0 | 2 |
| Dispatch | 1 | 1 | 0 | 0 |
| Array body | 7 | 5 | 2 | 0 |

Starting with exactly 14 steps, the pool can pay for `burn 1; drop a;`. It rejects `burn 2; drop a;` because only two steps are guaranteed. The trace shows the actual balance including private savings. When argument work comes in below its price, `reads=6 read_spent=4 read_returned=2` separates that saving from the body's `reserved=7 spent=5 returned=2`. The work column includes dispatch and both evaluations exactly once.

A `let` declaration adds a mutable word to the frame. A `state` block groups private words under a name, as in `state acc { sum = seed; count = 0; }`. Initializers read parameters and previously initialized words in source order. Each pays its expression cost and one assignment. Fields such as `acc.sum` live for one invocation and occupy the abstract call frame. V measures frame depth and does not charge separate pool cells for these words.

A computed condition costs its expression and one branch step. Only the chosen arm runs. Each arm includes the remaining statements if it continues. The checker takes the larger frame depth and joins the two work bounds by taking the larger coefficient for each term. This can exceed either price at the current length. A direct `if x == 0 { return; }` retains the one-step literal test. A computed guard can also return before a reservation. All work up to a refused reservation, including guard evaluation, is charged.

For functions with a single array the checker derives one of two storage guarantees.

- **Fixed length and capacity.** [Tail.call](../V/Borrow.lean) preserves both quantities, even on early return. The caller can continue with another pass or use a spare slot reserved before the call. The remainder of its bound still uses the same length `n`. A return inside the child resumes the caller.
- **Possible growth.** The function may reserve and append at most one word. A wrapper can forward this call as its final action, preceded only by read-only early-return guards. [Program.forward](../V/Borrow.lean) passes the result, unused steps and storage footprint back to the caller. On allocation failure the pool still owns the original buffer and may run its recovery block.

Each active array function needs one frame. Sequential children reuse the same space, so the caller adds one to the maximum child depth. The [codec](../examples/library/codec.vlib) infers `9*n + 1` steps and one frame for `encode`. Two calls with a literal baseline cost `2 * (1 + 1 + (9*n + 1)) = 18*n + 6` steps inside `encodeTwice` and need two frames. Linking normalizes each inferred polynomial once. The pool checks the full step reservation and frame bound before evaluating the call for its exact refund.

A wrapper can also use `try call appendRecord(buf, item) into acc else return;` before edits or a reservation. [Program.bind](../V/Continuation.lean) propagates refusal with one exit step. Success pays one store for a word result and continues with the actual returned owner. The continuation must preserve length and capacity. For its bound `R`, the caller reserves at most `R(n + 1)` because the child returns a length in `[n, n + 1]` and cost polynomials have nonnegative coefficients. The checker uses the same [polynomial substitution](../V/Polynomial.lean) for this rule and shifted budget proofs. On success the child and continuation reuse frames.

The evaluator supplies the loop index and length invariant. Nested loops, user-written invariants and terminal-owned arrays remain open. The resource proofs cover all inputs to a checked routine. The codec's behavior is separately [tested against reference calculations](Evaluation.md#development-rehearsal).

### Checking one position

A single-array helper can check one word as an index without a loop. The [channel quota library](../examples/library/channel-quota.vlib) uses the following block.

```v
if index bin = channel in balances {
  load balances[bin] into balance;
  set approved = amount <= balance;
  set balance = select(approved, balance - amount, balance);
  store balances[bin] balance;
} else {
  set approved = 0;
}
```

The offset is a 32-bit word expression. Arithmetic wraps **before** checking the index, so adding one to 4,294,967,295 selects zero on a nonempty array. The test compares the resulting unsigned word with the initialized length. Uninitialized capacity is inaccessible. The successful arm receives a checked address fixed at entry. Reassigning the word used to compute the address leaves it unchanged. The name cannot shadow the array or a word binding, serve as a word, or escape the arm.

Both arms can assign words, branch on words, check additional positions and run bounded or counted loops. Each loop contributes its entire bound to the arm that contains it. A load, store or swap requires a checked name for each address. A failed check introduces no address. Its arm can still use an earlier successful binding or check a fallback. For example, [compareExchange](../examples/library/network.vlib) waits for two successful probes before touching either word. A live element loan excludes this form, just as it excludes another traversal.

The [compiler](../V/IndexChecker.lean) checks a shared tail once in its original scope. `Path.weaken` forgets the inner address when the successful arm rejoins. The [proof](../V/IndexPath.lean) covers arbitrary straight-line edits in both arms followed by an arbitrary checked tail. The grant includes the offset expression, one test, the more expensive arm and the shared tail once. When a traversal arm ends in `break;` or `next;`, its price omits the skipped tail before the two arms are compared. Execution pays only for the selected path.

A [standalone check](../V/IndexGuard.lean) has a free exit and no traversal setup charge. Each use of a checked address costs one, with the indexed operation costs below. All paths preserve length, capacity and any spare slot. The [trace](../examples/library/channel-quota.out) shows 24 body steps for a present channel and 10 for a missing one, with 14 returned. Dispatch is separate. [Regression tests](../tests/checked_index.py)

### Walking an array by index

An indexed loop takes a natural cursor over `0 .. len(a) / d`, with an exclusive upper endpoint. The divisor is a positive natural literal and defaults to one when omitted. Each address names the destination or a declared reader and uses natural literals, the cursor, `len(a)`, and parenthesized expressions with `+`, `-` and `*`. Multiplication binds tighter than addition and subtraction and requires a literal factor. The straight-line body can load into an existing word binding, store a word expression, swap two initialized positions, or set a word binding. Word expressions still use wrapping arithmetic. [Array parser](../V/Parser/Array.lean) · [Indexed example](../examples/library/indexed.vlib)

For each live cursor `i < n / d`, the checker writes the length as `n = d*i + d + s` for natural slack `s`. This turns each address into an affine form in `i` and `s`. The coefficients of the left form must dominate those of the right form at every subtraction, including the constant, which proves that the subtraction cannot underflow. Checking that the length form dominates the address form plus one proves that the address lies within the initialized prefix. The checked loop runs on a vector of exactly that length and preserves the buffer's allocation. [Address proof](../V/IndexProof.lean) · [Indexed execution](../V/IndexLoop.lean)

An address costs one step per syntax node. A load adds one to its address cost. A store adds one and the word expression cost. A swap adds four to the sum of its two address costs. A set costs one plus its word expression. For body cost `C`, the loop spends `3 + floor(n/d)*(C+2)` steps, including setup, each successful test and cursor advance, and the final test. Its polynomial bound is `3 + n*ceil((C+2)/d)`. For example, the reversal body costs ten per swap and its loop spends `3 + 12*floor(n/2)` under the exported bound `3 + 6*n`. [Indexed loop pricing](../V/IndexLoop.lean)

With control flow, the [scoped traversal](../V/CountedPath.lean) charges three at entry, one live test per visit and the chosen path, including one step to advance or stop. Let `P(N)` bound a visit including that test and decision, where `N` sums initialized lengths across all buffers. For the selected buffer of length `n`, there are at most `floor(n/d)` visits. V collects like terms of `P` and rounds each coefficient up after dividing by `d` to obtain `R`. Thus `P(N) ≤ d*R(N)` and `floor(n/d)*P(N) ≤ N*R(N)`. [Cost.group_paid](../V/Polynomial.lean) proves this even when an inner scan or call contributes a size-dependent price.

In [duplicate suppression](../examples/library/suppress.vlib), setup and two word bindings cost seven. Each outer visit costs six plus at most three to set up an inner scan, eleven per inner visit and three to restore the saved key. The ceiling is `7 + 12*n + 11*n*n`. The [six-slot run](../examples/library/suppress.out) performs three inner scans and five clearing stores. It spends 220 of 475 steps.

### Bounded visits

A library can choose the next position from a loaded word. In [path compression](../examples/library/links.vlib), the first pass follows parent pointers for at most `len(links)` visits. It sets a flag on finding a root. A cycle can exhaust the count, so the second pass checks that flag before editing anything. The [language reference](Language.md#bounded-visits) shows the smaller root test.

For an initialized length `n`, the limit `L` is a literal, `n` or `bits(n)`. On empty input these allow the literal number of visits, zero visits or one visit respectively. Each visit starts with the current words and array and any addresses from the enclosing scope. A word probe wraps before checking the initialized length. A successful probe binds its address throughout its arm, including nested tests. Neither a failed probe nor spare capacity grants access.

Let `C` bound every path through one visit. Each word or position test adds the cost of its expression, one for the test and a bound covering both arms. For constant prices use the larger arm. For length-dependent prices V takes the larger coefficient of each term. A checked address costs one. Indexed operations use the prices above. Each `next;` or `break;` costs one. The loop reserves `2 + L*C` and pays two plus the costs of the paths taken. Both stopping and running out of visits continue after the loop with all completed edits, the same length and capacity, and any reserved slot intact.

A [fixed call](Language.md#keeping-a-checked-position-across-a-call) adds the word argument prices, one dispatch step, the helper's bound and one step for a result assigned with `into`. A void call has no result charge. An inlined call omits dispatch and its frame. Argument evaluation and the helper pay actual work. The caller resumes with all its positions and any spare slot. A helper can contain a loop, so extracting a call can make the visit price depend on length. A call in a skipped arm spends zero. Admission still checks the advertised depth.

A nested `repeat` contributes its own `2 + L*C` to the enclosing path. A nested counted loop uses the grouped rate above. [The composition proof](../V/IndexPath.lean) adds the cost of the outer continuation once and passes it the state left by the inner loop. A zero limit still costs two. No call frame is needed for nesting. The [selection sort example](../examples/library/selection-sort.v) reserves 682 steps at length five, spends 404 and returns 278.

[Scan.work_le](../V/Scan.lean) proves this work bound independently of whether the algorithm has reached its goal. The author chooses the limit. For example, [galloping search](../examples/library/gallop.vlib) first doubles the one-based position, then halves the remaining interval. Using `bits(len(a))` for both passes reduces the six-word call grant from 883 to 158 compared with allowing 32 visits in the second pass. [Tests](../tests/gallop.py) compare both probe sequences and check the results against a lower-bound search.

### Amortized visits

For `repeat len(a) prove { amortize pos by 2; }`, V checks a claim about each path that can reach `next;`. The word either stays unchanged or advances exactly two without wrapping and with its new value at most the initialized length. A successful check of `pos + 1` in the buffer supplies the length fact. A separate `if pos > 4294967293 { break; }` rules out wraparound. Both facts must hold on the path that advances. A checked address from a different expression cannot justify the increment.

Let `D` be the stride, `M` the maximum visit price, `I` the largest continuing price without progress, and `B` the largest break price. A missing kind of exit costs zero. Let `L` be the visit ceiling and `n` the initialized length, summed over the buffers in a shared-reader call. V uses the following loop allowance.

```text
slope = ceil((M - I) / D)
steps = 2 + B + I*L + slope*n
```

Each visit receives `I` steps. A visit advancing by `D` can spend another `slope*D` because that much potential disappears from `slope * max(0, n - pos)`. The final break can consume `B` once. Exhausting the visit limit requires no extra break. This proves payment even when a word starts beyond the buffer or an early break changes it arbitrarily. The original visit limit and program behavior are unchanged. The separate break allowance and rounding can make small calls more expensive to admit.

In [packed readings](../examples/library/packed-reads.v), one visit decodes a pair and advances. The next adds the decoded reading to a checksum without advancing. Here `M = 30`, `I = 9`, `B = 13` and `D = 2`. Including initialization and return, the ceiling changes from `30*n + 12` to `20*n + 25`. The five-word example [spends 101](../examples/library/packed-reads.out) with either proof.

**Extract the writes and checksum.** The [comparison](../tests/amortized_calls.py) puts the store in a fixed helper and the idle addition in a second helper. The advancing visit now costs at most 37, the idle visit 13 and the break 13. The slope is `(37 - 13) / 2 = 12`. Paying for every idle visit adds another 13 per word. The resulting `25*n + 25` reserves 150 for five words. The run spends 123, including two calls to each helper. Both helpers reuse the same child frame.

A [call](../V/IndexCall.lean) has one execution rule across both pricing methods. The [checker](../V/IndexChecker.lean) evaluates the call bound at zero for a candidate constant. It then uses coefficient comparison to prove that this candidate covers every size. A hit pays for argument evaluation, dispatch, actual helper work and any result binding. A skipped call spends nothing.

[Path evidence](../V/VisitProgress.lean) propagates obligations through the existing branches, checked indices and shared tails. [Formula evidence](../V/VisitEvidence.lean) relates the recognized guards and writes to their compiled evaluators. [The potential theorem](../V/VisitAmortization.lean) proves payment for the same traversal interpreter. The proof covers resource use. The author still has to choose enough visits to finish the algorithm.

### Descending through an array

`descend i in a { ... }` starts at index zero when the array is nonempty. Inside the body, `if index child = E { ... } else { ... }` computes a natural number from the cursor, literals and length using the same affine arithmetic as a counted loop. The [checker](../V/IndexProof.lean) requires `E ≥ 2*i + 1` for all live cursors, even if a particular word condition might imply a stronger fact. Thus `2*i` is rejected because it would keep the root at zero. The test `E < len(a)` is dynamic. Its true arm gains a checked index called `child`. The false arm has no such index. A sibling test may retain an earlier successful binding.

[Path instructions](../V/IndexPath.lean) can use the current cursor and checked successors for loads, stores and swaps. A word-valued `if` takes its first arm for a nonzero result. An omitted `else` falls through. After an index test, the shared tail may still use earlier checked successors. Every complete path ends with `break;` to resume after the loop or `next child;` to advance and discard all child bindings. An advance requires a successful index test on the current path. The buffer keeps its length, capacity and any reserved slot.

The [termination proof](../V/Descent.lean) assigns a live cursor width `floor(n/(i+1))` and a stopped cursor width zero. Advancing at least doubles `i+1`, so it at least halves the width. [Traversal.complete](../V/Traversal.lean) proves the walk finishes within `bits(n)` visits. A live cursor always has positive width.

Setup and the empty check cost two steps in total. An index probe or word branch pays for the expression and one test. The grant uses the larger arm and execution charges the selected arm. A named address costs one, and `break` or `next` costs one. With maximum path cost `C`, the loop reserves `2 + C*bits(n)` even for an empty input, which only spends two. The [examples](../examples/library/descent.vlib) rely on the caller to supply a heap with ordered subtrees or an ordered search tree. Those data invariants are outside the current contracts.

### Ascending from the last word

`ascend i in a` starts at `len(a)-1` on a nonempty array. The empty case skips the body. It shares the [walk interpreter](../V/Descent.lean), scoped instructions, setup cost and `bits(n)` visit bound with descent. The only upward probe form is `if index p = (i - 1) / d`, with a literal divisor of at least two. The root goes directly to the failure arm before subtraction. Either arm pays five expression nodes and a test. A successful probe proves `2*(p+1) ≤ i+1`, preserving `i+1 < 2^left` as the visit count decreases. No parent can loop at zero.

### Shrinking prefixes

```text
for end in reverse 1 .. len(a) {
  swap a[0] a[end];
  call siftDown(a[0 .. end]);
}
```

The [prefix loop](../V/Prefixes.lean) visits `n-1` down through 1. Empty and singleton arrays skip it. Before the call, indexed edits see just the active window through `end`, inclusive. A length expression in that block denotes the active length. The mandatory final call sees the shorter prefix excluding `end`. The helper takes no word arguments, returns no word and must preserve length. The separated suffix is inaccessible throughout the remaining iterations. The whole loan, including its original capacity and any reserved slot, returns after the loop.

For block cost `E` and callee price `C`, the public charge is at most `3 + n*(3 + E + dispatch + C(n))`. The loop pays setup and the final test once. Each visit pays for the test, prefix binding and advance, the edits and the actual call. The checker models a partition of existing storage. Its Lean evaluator represents the frozen suffix with a list and reconstructs the full array at the end. Host storage and timing are separate from V charges.

### Pool words and call exits

A pool word is a named cell. Its value can be read any number of times. The handle can be moved, reassigned or dropped. Branches and call blocks share the pool store and leave live bindings available to subsequent commands. The pool must finish with no outstanding handles.

* `word count = min(limit, len(weights) / 2);` evaluates a natural number. Length means initialized length. A literal, a word read and a length query cost one step each. Division by a positive literal adds two steps including the divisor, and `min` adds one to the costs of both arguments. Binding or `set` adds one. This example costs six steps. Binding needs one new cell and assignment reuses the existing one.
* Counts stay exact through minima and division by positive literals. Other arithmetic, comparisons and `select` require word inputs. Storage and word operands reject counts above 4,294,967,295. [Expr.toWord_exact](../V/PoolWord.lean) proves that successful conversion preserves the value. Word operations wrap at 32 bits. In particular, `1 / 0` now produces zero in a pool too.
* `if count == 0 { ... } else { ... };` compares a count expression to an immediate natural. Either operand order and both `==` and `!=` cost the count expression plus one. Other conditions evaluate a word and spend one more step to test for nonzero. Only one block runs.
* `call smallest(low, weights, word count)` passes a copy. Immediate literals are free. Every other argument costs its expression price, one for a name or three for `word count + 1`. The trace reports this work as `reads` in addition to the body reservation. Admission requires both, even on refusal. [Pool.apply_resources](../V/Transfer.lean) and [Transfer.reads_accounted](../V/PoolWord.lean) relate the call to the same loan with literal arguments, including its preflight, result and refund.
* `then { ... }` runs on success, including an early return. `then word x` binds a fresh word for one step and one cell. Either that binding or `then push q` can precede the success block. The loan ends before delivery. A refused call skips both delivery and success, returning the owner and its refund before `else`. Missing storage for a successful delivery is a checking error.

#### Committing an initialized report

A two-input cursor can end with `commit report(count, points);` instead of a return. The destination must be the exclusive array, the field list must be nonempty and the loop cannot emit. If the initialized prefix is too short, the unguarded call refuses before initializing locals or visiting inputs, even if capacity is sufficient. Its inferred body reservation and charge are both two. [Entry guards](#stream-entry-guards) run before this check and can require earlier initialization. A declared budget governs both direct calls and [ownership loans](Ownership.md#report-loans). Pool traces record a refused commit as `short` and a refused growth request as `full`. An owned call returns a built-in `commit` with `ok` and `short` exits. Both carry the destination and both readers. Neither exit allocates scratch. The destination keeps its length, capacity and every word after the committed prefix.

On success, the cursor scans once. Each field costs its expression plus one store. The expressions read the final local frame. [Cursor.writeFields_spec](../V/Cursor.lean) proves that the updated range consists of the evaluated fields, with length, capacity and the remaining words preserved. There is no growth, temporary array or intermediate result visible to the caller. Atomicity here concerns a single exclusive loan. The model has no concurrent observer. The [length quote](../V/Reservation.lean) uses the same test as execution.

### Fixed edits with readers

The [checked path](../V/IndexPath.lean) records a destination or reader slot with each address. The corresponding initialized length bounds the position. A reader load costs two steps, the same as a load through a checked destination position. The interpreter threads a fixed-length destination vector and a word frame through the edit. The readers stay outside this mutable state.

For a loan with lengths `d, r₁, …, rₖ`, the public size is their sum. Every loop limit can safely use this size in its bound because each actual length is at most the sum. Execution uses the length named in each limit. The [fixed effect](../V/IndexedInputs.lean) certifies successful completion, fixed destination length and capacity, and zero scratch on every input. A missing position takes the ordinary miss arm.

A fixed helper sees just the destination. Its allowance can use the total size for an upper bound. In the [unequal-length test](../tests/index_call_scope.py), a helper increments all `d` destination words once for each of `s` reader words. It costs `5*d + 1` per scan. Including dispatch and the visit decision gives `2 + s*(5*d + 3)` actual work. Both `(d, s) = (2, 3)` and `(3, 2)` reserve 142 steps at total size five. They spend 41 and 38 respectively.

[Matrix multiplication](../examples/library/matrix.vlib) checks at `31*n*n + 44*n + 16`. On three four-word buffers the entry grant is 5,008 body steps. The loop makes four outer visits and stops each dot product after two terms. It spends 460 body steps, returning 4,548. The full pool needs 5,042 credits available initially and spends 497 including setup, dispatch and drops. Run `v funding examples/library/matrix.v` to see the limiting transfer.

### Variable-length output

A stream signature takes one exclusive destination, one or more shared input arrays and optional word arguments. A pool call names the destination first. [The transfer](../V/Transfer.lean) removes that owner before looking up readers in the remaining store. Two input positions may name the same live array. The destination cannot be an input. The size `n` includes the entry destination length and each input position, including repeated names.

A stream can initialize local words, scan inputs in sequence, emit words between scans and finish with a return. A loop can `set` local words and use `emit dst expr;` inside either arm of a nested word test. A general test pays for evaluating its expression plus one transfer per pass. A single emission under an immediate equality guard still costs one tick for the guard. The bound takes the larger arm price and the larger possible output count. Output stays unreadable to the stream. This makes the following two passes possible.

1. Plan with the source words, private state, output length, capacity and peak counters. Each append to a full destination updates capacity to `max(1, 2*c)` and considers `c + newCapacity` at the peak. No output words are materialized. The header and other owners stay live.
2. Check the peak against the original destination capacity plus free cells. On refusal pay the planning work, one check and one exit step. Return the whole original store, zero scratch and no result. On success replay the scans, actually append the words, and pay for the check and the successful return. The destination is committed once.

[Stream.Script.agrees](../V/Stream.lean) relates the two passes for every input and starting state, including the final capacity and peak. `Script.growth` bounds the number of new words with one coefficient per input and a constant for emits outside loops. [Pool.stream_resources](../V/Transfer.lean) proves the refund, scratch limit and store behavior. This is an abstract storage model. Lean's own temporary data structures are outside the cell ledger.

Each pass pays for initialization, one setup per loop, one visit per element, assignments and any guard tested. An emit with expression cost `e` costs `e + 1` to plan and `e` plus the actual push to write. By `Buffer.push_amortized`, the two passes cost at most `2*e + 5` per emit after accounting for the change in potential. Initial potential is at most the entry destination length. The checker adds rates for repeated scans of each formal, then takes the maximum across inputs and the destination rate of one. Multiplying that maximum by `n` covers the weighted sum. This yields `21*n + 15` for [concatenation](../examples/library/concatenate.vlib), with at most `len(first) + len(second)` new words.

### Calling a helper for every input word

A second form of stream body is a single read-only loop with a single void call. The destination and input must be distinct. The child takes the destination and word expressions over the current item and the caller's frame. This form cannot mix emits or additional statements with the call.

```text
fn insert_batch(mut array sorted_words, array incoming) steps infer {
  for item in incoming {
    call insort_right(sorted_words, item);
  }
}
```

For a child that may grow, V reserves one slot per input before any edit. With destination length `d`, capacity `c` and input length `m`, the new capacity is `max(c,d+m)`. Growth needs `d+m` free cells while the original allocation is live and costs `d` copy steps. A refused operation costs local initialization and two steps. It keeps every original word and invokes no children. An existing spare allocation can cover the whole batch. A fixed-length child always reuses the original capacity.

`Program.spare` proves that a child starting with a spare slot succeeds with unchanged capacity and zero scratch. `Program.prepared` uses the child's spare-slot work bound. The batch maintains enough space for all remaining visits, so copying occurs at most once in the initial preallocation. At visit `i` the destination length is at most `d+i`, so the monotone prepared bound `B` can be evaluated at `N=d+m`. For initialization cost `I`, argument cost `A` and dispatch charge `D`, a growing batch has global ceiling `I + 2 + N + N*(1 + D + A + B(N))`. The standalone `N` covers the single possible copy. Fixed helpers and batches with enough capacity spend zero copy steps. Each visit pays actual work and child frames are reused. [Prepared child](../V/Batch.lean) · [Batch scan](../V/BatchKernel.lean) · [Length-specific reservation](#quoting-a-stream-call)

Both `call` and `try call ... else return` are accepted for this whole-loop form. A reservation refusal propagates to the pool before iteration. All stream forms accept one mutable destination. A pool can call them directly. An owning caller can also [lend a destination and reader](Ownership.md#stream-loans) to a checked batch. See the [trial](../trials/01-bisect/README.md) and [fixed-size gain stages](../examples/library/gains.v).

### Capped stream contracts

A library can bind an earlier stream under a new public name. [The checker](../V/StreamContract.lean) requires one destination, one reader, the same word arity and result type, and an explicit work bound, frame count and refusal bound. Parameter names may change. The growth limit must occupy the same word position. A contract adds no frame or dispatch tick. The name on the right must be visible from the declaring library.

```v
contract fn smallest(mut array out, array input, word count)
  steps at_most 77*n*n + 113*n + 7 frames 3
  append capped count on full steps at_most 3 = nsmallest;
```

Write `d` for destination length, `c` for capacity, `m` for input length, and `k` for the designated word. The allowance is `a = min(m, max(0, k-d))`. Entry needs the advertised body grant `G(d+m)`, one additional invocation step and the advertised frames. This price is uniform across all call modes, even for a known zero limit. Target search keeps the source-checked alias intact. An alternative loop estimate can be larger at some lengths, even when the optimized code is cheaper. Rechecking the alias against every such estimate could prevent pricing unrelated functions. A caller can predict the exit from the number of free cells.

| Condition | Exit | Destination | Temporary cells | Guaranteed body refund |
| --- | --- | --- | --- | --- |
| `d+a <= c` | Success | Length in `[d,d+a]`, capacity `c` | 0 | 0 |
| `d+a > c` and at least `d+a` cells free | Success | Length in `[d,d+a]`, capacity `d+a` | Old capacity `c` | 0 |
| Otherwise | Full | Original owner, contents and capacity | 0 | `max(0, G(d+m)-R)` |

Here `R` is the declared refusal bound. The old block stays live during copying. The new block must fit in its entirety. [Preallocation](../V/Preallocate.lean) proves the table against the executable result. A final fixed-length pass preserves it. A guard returning when the limit is zero also preserves it because the growth allowance is then zero. A guard that can bypass a nonzero allocation loses this evidence. The checker rejects a provider missing the evidence, even if its length bound matches.

The public quadratic grant covers both selector estimates. For the heap the checker uses `bits(n) <= n+1` in `77*n*bits(n) + 36*n + 7`. For insertion it compares coefficients against `17*n*n + 17*n + 3`. The [substitution tests](../tests/shortlist.py) also request the heap's tighter estimate. Only the heap satisfies it.

[The proof](../V/Substitution.lean) establishes a common receipt for every accepted implementation. Any condition on the exit tag, required credit, guaranteed refund, frames, final capacity and scratch survives substitution. [Pool accounting](../V/Transfer.lean) debits the promised maximum for that exit. Execution returns all surplus, so the client cannot accidentally fund the next operation from savings unique to one implementation. The [retry example](../examples/library/shortlist.out) uses every guaranteed step. Increasing the published refusal cost from three to four breaks the retry, even with an unchanged provider.

The same rule applies to a [nested loan](Ownership.md#nested-calls-through-a-contract) inside an `own fn` when the stream price has an affine or [quadratic upper bound](Ownership.md#quadratic-time-after-growth) accepted by the checker. The [loan proof](../V/LinearStreamLoan.lean) uses the same debit as a pool call. On success the debit equals the body grant. On refusal it is the smaller of that grant and the published refusal cap. Dispatch and operand charges are separate. Savings beyond the guaranteed refund stay unavailable through every enclosing call during preflight. The [substitution proof](../V/NestedSubstitution.lean) covers the gate and public receipt, including the peak while the previous destination remains live.

The checker still links concrete code and computes the closed pool's actual values. A continuation that reads a particular element, relies on an exact length or calls a provider by its original name needs additional reasoning. The aliases leave imported names visible. The contract makes no promise about sortedness or which words were selected.

### Named visits

The [leaderboard](../examples/library/scores.v) defines a void function with one length branch, one growing call below the limit and one fixed call at or above it. It takes its state as word parameters. An individual call tests the destination length and then runs the selected arm. A batch can pass an incoming parameter as the limit in any argument position. When the limit is a loop item, a local or a computed expression, the caller gets the ordinary one-slot-per-visit bound.

[Visit.capped_run](../V/Visit.lean) proves that with the required space each prepared step produces the same buffer as the direct call, succeeds without scratch and pays exactly the additional loop, argument and dispatch costs. The [batch checker](../V/Batch.lean) accepts either a named policy or local branches through the same per-visit obligation. It derives the preallocation and price for the entire scan. An explicit direct step budget pads each visit while preserving the cap in both direct and inline modes. [Regression cases](../tests/visits.py) extract independent visits from heap selection and weighted telemetry.

### Calling different helpers below and at a limit

A stream with one read-only input can use a length test as its entire loop body. The test names the mutable destination and an outer word parameter `k`. Each branch contains zero or more void calls on that destination. Below the limit at most one call may grow the array. Fixed edits before and after it run in order, and a later scan pays for the possible extra element. The calls can take different word expressions over the current item and the frame. The full branch must preserve length and cannot reserve. [Selection library](../examples/library/selection.vlib) · [Telemetry library](../examples/library/telemetry.vlib)

```text
for item in src {
  if len(dst) < k { call append_sample(dst, item); }
  else { call count_overflow(dst, item, weight); }
}
```

If the below-limit arm can grow, V reserves room for at most `a = min(m, max(0, k-d))` new words before any helper runs. In the example, the public summary reports `append at_most min(len(src), max(0, k - len(dst)))`. Capacity becomes `max(c, d+a)`. If growth is needed, it takes `d+a` free cells while the original allocation is still live and costs `d` copy steps. Refusal leaves the destination intact and runs no helpers. A destination already at or above the limit needs no additional capacity, and each remaining input still executes the full arm. When both arms preserve length, the loop always uses the original capacity and its append bound is zero. [Capped traversal](../V/BatchKernel.lean) · [Bounded traversal tests](../Workloads/Bounded.lean)

[The sequence tests](../tests/batch_arms.py) edit the destination before an append and double the result afterward. Batch preallocation ensures that refusal skips all three calls. A named visit can also be called directly, where editing before a failed reservation could expose a partial change. Named visits retain their single-call rule.

### A final pass after a batch

An ordinary or capped helper loop may end with one fixed-length call on the destination with no word arguments. Use `call finish(dst);` for a void helper or `return call finish(dst);` to forward a word. Forwarding pays the usual one return step in addition to dispatch and the helper body. The [sample capture library](../examples/library/sample-capture.vlib) pays `5*n + 7` for this final pass on a log of length `n`.

The final helper runs only after a successful preallocation and traversal. An entry guard or allocation refusal skips it. A successful batch with an empty input still calls it. [BatchFinish](../V/BatchFinish.lean) prices the helper at the largest possible output length, runs it at the actual length, and reuses the visit frames. The maximum length is the entry length for non-growing visits, `d+m` for ordinary growth and `d+min(m,max(0,k-d))` for capped growth. An explicit public step contract must cover both parts.

The checker needs a common price for both visit arms. [VisitBound](../V/VisitBound.lean) can prove one already covers the other by bounding shifted bit lengths. In particular, `bits(n+1) ≤ 2*bits(n)` lets the heap replacement bound cover the insertion bound. If neither proof succeeds it keeps the coefficient-wise join. The rewrite only affects the grant.

### Two input cursors

A [cursor loop](../examples/library/combine.vlib) occupies the stream body, optionally followed by a return. It names both read-only parameters in declaration order. The actual inputs can alias each other. Only the predicate sees the two heads. A nonzero result chooses the left head. Once one side runs out, the loop consumes the other side without evaluating the predicate. The body sees the chosen item and can assign locals and emit words. The next predicate sees the updated frame. Ordering and the choice of tie breaker belong to the library author.

For lengths `a` and `b` let `t = a+b`. Each visit advances one cursor. The [Lean traversal](../V/Cursor.lean) indexes the original arrays and uses the sum of remaining lengths as its decreasing measure. The number of predicate evaluations is at most `p = t−1` if both inputs are nonempty, and zero otherwise. With predicate price `P`, single-pass body price `B`, initialization `I` and exit `R`, the inferred reservation is

```text
I + 2 + copy + (1 + B)*t + P*p
```

A single-pass assignment or emit costs its expression plus one. A conditional emit also pays one for the test and skips the write on a miss. If a body can emit at most `e` words, [preallocation](../V/Preallocate.lean) requests room for `e*t` additional words, including all possible conditional emits. It reuses sufficient capacity. On growth, the new capacity equals the old length plus `e*t`, the old allocation counts as scratch and `copy` is the old length. Otherwise `copy` is zero. Refusal costs `I+2` and preserves the owner. The [prepared-step proof](../V/Stream.lean) ensures every possible write fits after admission. No dry pass is needed.

For the merge example `P=3` and `B=2`. A fresh output needs exactly `t` slots and no resize scratch. A preexisting destination that must grow can need additional scratch proportional to its original capacity. The one-frame bound and storage accounting apply to V's abstract machine.

### Stream entry guards

A sequence of leading `if name == literal { return ...; }` statements can precede any stream form. Each test reads a word parameter, a local or a state field, costs one tick and stops immediately on a match. If any test needs a private word, the frame is initialized before the first test. A matching return pays for initialization once. Continuing shares that initialization with the first pass. A successful two-pass stream also pays to initialize the write pass. A bare return costs one tick. A matching guard requires no additional array capacity. The frame bound still covers the whole function.

For guards on public parameters of an inferred stream, the caller supplies the argument words before preflight and [StreamFn.guard](../V/StreamGuard.lean) prices only the chosen continuation. The `quote` command can do the same with `--words` followed by all scalar arguments. With only lengths, the quote takes the larger bound at each fork. [The reservation proofs](../V/Reservation.lean) establish that the scalar quote covers the actual charge and is no larger than the length-only quote. Explicit step contracts still reserve their published ceiling in direct mode.

A guard chain reading private words uses the uniform ceiling, including with `--words`. [StreamFn.withFrame](../V/StreamGuard.lean) keeps private slots out of the public parameter list. The ordinary output bound covers all possible writes. This form exports neither a capped preallocation guarantee nor a report loan. A guard can bypass preallocation or return successfully without committing a report. [Interaction tests](../tests/word_scope.py) cover both kinds of continuation.

### Word results and early exits

An array function declared with `returns word` must return a 32-bit value on every successful path. [Result](../V/ArrayLoop.lean) is indexed by the declared result type. [Completion](../V/Borrow.lean) distinguishes success from allocation refusal. A successful zero is a word. A refusal has no payload. [Routine.word_receipt](../V/ArrayRoutine.lean) proves this distinction, preservation of the original owner on refusal, and exact accounting of work and refunds. `Routine.fixed_receipt` proves that fixed routines always succeed and retain the original length and capacity.

The `return` in `try reserve buf else return;` carries the refusal even in a word function. A `try call` can propagate the same outcome. On success `push buf item;` consumes the spare slot. [Tail.push](../V/Borrow.lean) substitutes `n+1` into the bound of the fixed-length continuation. It can scan, call fixed helpers, edit or return a word. Another append or reservation is rejected.

An expression return pays one step to exit plus its expression cost. A nested call uses `into` to pay one extra step to write the result to an existing local or word parameter. Arguments are evaluated first, so `call firstPhase(buf, origin) into origin;` uses the old `origin` as the fallback.

A loop whose body always returns has two possible costs. For an empty array it pays one setup step and runs the continuation at length zero. Otherwise it pays setup, one visit and the body. [Body.scan_cost](../V/ArrayLoop.lean) proves the following bound, where `L` bounds one body execution and `R(n)` bounds the remaining statements.

```text
ordinary loop and continuation    1 + n * (1 + L) + R(n)
body always returns               1 + max(1 + L, R(0))
```

The [encoder example](../examples/library/levels.vlib) makes the tradeoff visible. The uniform five-step bound for `firstPhase` replaces `4*n + 3`. An empty input spends three steps and returns two. For an explicit contract with a smaller constant term, the checker also tries the ordinary loop rule. A conditional early return alone does not prove that the loop stops on the first visit.

A wrapper can use `return call append(buf, item, 0);` to forward a result or refusal. The wrapper pays one invocation step, the argument expressions and a return step on both exits. The child gets a frame. The checker preserves its storage guarantee. Forwarding a growing child is valid only before any edits. Use `try call ... into ... else return;` to continue with the new length after success.

At the pool boundary `call f(a) then push dest;` denotes two consecutive transfers on success. The first returns the exclusive loan and refunds unused work. The second spends from the updated balance and uses the ordinary queue or array push rule. The destination may be the returned array, including when the push needs a resize. Insufficient fuel or cells for that push rejects the pool. The [packet trace](../examples/library/packet.out) shows both transfers separately. An optional `else` block handles only a refusal by the function. On that path the pool skips the push and enters recovery with the refund available. The [journal retry](../examples/library/journal-retry.out) exercises both exits.

## Checker memory

`check` keeps the current admission state and drops prior audit messages. `trace` retains the full audit. A Lean compiler simplification theorem in [Pool.lean](../V/Pool.lean) proves equality of the two check results, including errors. Both modes still evaluate array calls on the concrete inputs during preflight. The optimization removes retention of old states during summary checking. It gives no bound on memory used to produce a detailed trace.

Run `python3 tests/pool_memory.py .lake/build/bin/v --check` after building. The script uses GNU time on Linux and starts a separate process for each measurement. Local peak resident memory in MiB was measured before and after the change on 13 December 2026. All six pool summaries were identical across builds.

| Workload | Before | After |
| --- | ---: | ---: |
| 1,000 pushes | 24.3 | 7.4 |
| 2,000 pushes | 66.4 | 7.8 |
| 4,000 pushes | 207.1 | 11.8 |
| 6,000 pushes | 285.7 | 14.9 |
| 2,000 pushes then 3,000 zero draws | 68.6 | 12.8 |
| 2,000 pushes then 3,000 writes | 178.8 | 14.9 |

These are host measurements. For example, the 6,000-push program has a peak of 12,289 abstract cells under either build. The benchmark checks growth ratios and the write versus draw control with a margin for allocator variability.

A second control uses the ticket library to fill two million words and then optionally visits them with an empty helper. The [batch kernel](../V/BatchKernel.lean) now reads the input array directly and carries the work and peak through a tail-recursive walk. The [review follow-up](Review.md) records the before and after measurements. The regression allows 32 MiB above the input-only control.

## Proof boundaries

- [Borrow.Outcome, Program.guard_receipt and Program.refusal_receipt](../V/Borrow.lean) give the length, peak storage, unchanged-on-failure and work guarantees. [Pool.invoke_resources](../V/Transfer.lean) relates either exit to the exclusive owner and the full call charge. [State.invoke_balance](../V/Pool.lean) relates the immediate free balance to work reserved and the settled balance to actual spending. [Transfer.reads_accounted](../V/PoolWord.lean) separates argument savings from the callee’s refund.
- [Word.mac_exact and Buffer.muladd_spec](../V/Buffer.lean) establish arithmetic correctness, the one-word growth limit, and work and storage bounds. [Pool.muladd_resources](../V/Transfer.lean) connects the checked operation to the updated owner, charge, and simultaneous footprint.
- [Queue.push_items, Queue.pop_items and Queue.rebalance_eq](../V/Queue.lean) establish FIFO behavior and transfer work. The potential lemmas connect those operations to the pool balance.
- [Pool.spawn_resources, Pool.spawnFrom_resources and Pool.dispatch_resources](../V/Transfer.lean) specify the slot, grant and work consequences of each successful transition. [Job.dispatch_succeeds](../V/Job.lean) connects the actual bounded interpreter to the declared budget. A job with a zero-step entry bound may run with no grant, and dispatch still costs its administrative step.
- [Pool.check_sound](../V/Pool.lean) connects successful checking to a complete trace. It proves admission in source order, closure of all handles, peak bounds, the total work bound and conservation. The proof covers the Lean syntax tree and the abstract costs. Parsing, formatting, implementation overhead and OS behavior lie outside it.

## What would make parallelism a guarantee?

The present dispatcher is sequential and runs one selected job to completion. Many jobs may be pending. A slot is storage and a grant is a consumable permission. Neither establishes that two jobs can run simultaneously.

A future parallel backend would also need a bound on worker capacity, a rule for dividing frame capacity among overlapping jobs, and a scheduler assumption. To establish eventual completion, one possible assumption is eventual service for every continuously eligible job. To establish a deadline, specify a minimum service over each time interval, including interference and scheduler overhead. A per-job maximum alone cannot imply that minimum.

The [seL4 MCS tutorial](https://docs.sel4.systems/Tutorials/mcs.html) describes scheduling contexts as capabilities with CPU-time limits. The [seL4 manual, chapter 6](https://www.sel4.systems/Info/Docs/seL4-manual-latest.pdf#page=42) distinguishes those limits from the priority and schedulability analysis that determines service. V adopts that distinction in a much smaller abstract machine.

## Quoting a stream call

The checker keeps a ceiling in `N`, the sum of the array lengths, and a reservation for the particular destination length `d`, capacity `c` and input lengths. The [quote theorem](../V/Reservation.lean) proves that for any buffer contents and available space, the body charge is at most the reservation, which is at most the ceiling. The pool checks the reservation before running a child and charges one extra invocation step. A declaration with an explicit upper bound keeps the public reservation opaque.

For an inferred emit stream, the reservation is its fixed cost plus the sum of the rate of each input times that input's length, plus the initial destination potential `max(0,2d−c)`. For a batch with `m` words and a growing child, reserve initialization and two setup steps, add `d` for copies only when `d+m>c`, and sum the visit bounds at `d,d+1,...,d+m−1`. A fixed child always sees length `d`. A visit includes the loop tick, argument evaluation, dispatch and the helper's checked bound for its entry conditions. A growing helper enters with a spare slot and uses its prepared bound, which preserves any explicit padding under direct pricing.

For an inferred capped batch with a growing below-limit helper, let `V(n)` cover either branch at destination length `n`, including the loop tick, length test, argument evaluation, dispatch and helper bound. The below-limit helper contributes its prepared bound, and the full helper contributes its fixed-length bound. With initialization cost `I` and `a = min(m, max(0, k-d))`, the reservation is

```text
I + 2 + copy + sum(V(d+i) for 0 <= i < a) + (m-a)*V(d+a)
```

Here `copy` is `d` when `c < d+a` and zero otherwise. Quoting without word arguments allows a slot for every input, so it uses `a = m`. When both helpers preserve length, the inferred quote uses `I + 2 + m*V(d)` with no copy charge. An explicit step contract sets the direct reservation and retains the checked append bound in the public summary. The cap limits storage and the lengths used to price visits. Every input still takes a visit unless an entry guard returns first. [Capped visit bounds](../V/BoundedVisits.lean) · [Stream quote](../V/Reservation.lean)

[VisitSum.lean](../V/VisitSum.lean) proves a compiler rewrite. At fixed length multiply the visit bound by `m`. For a growing affine visit cost `a*n+b`, use `m*(a*d+b) + a*m*(m-1)/2`. The same rewrite handles linear combinations of lengths, constants and shifted bit lengths. Define `F(t) = t*bits(t) + 2 - 2^bits(t)`. Lean proves `F(t+1) - F(t) = bits(t)` including at zero and powers of two. The sum of `bits(n+k)` over the growing prefix of length `a` is `F(d+k+a) - F(d+k)`. This avoids visiting all `a` lengths. Products of two varying terms still use a tail-recursive sum. Quotation does not construct or scan the input buffers. The arithmetic of quoting belongs to the checker, outside the abstract instruction ledger.
