# How V features compose

V checks what a caller must supply, what a callee can change, and what comes back on each exit. Resource estimates may be conservative. The meaning of a successful return, a refused allocation or a moved owner must hold even when the only available estimate is a worst-case bound.

## Follow one call

The [alert library](../examples/library/window.vlib) borrows a log to count alerts and uses the result to decide whether to edit the same log.

```v
own fn acknowledgeOpeningWindow(array, word count) returns array
prove { grant <= 15*count + 15, extra_cells <= 0, frames <= 2; } {
  borrow countOpeningAlerts(count) into alerts;
  if alerts == 0 {} else {
    borrow acknowledgeOpeningAlerts(count);
  }
}
```

1. The [pool](../examples/library/window.v) moves the log into the call. It supplies a word by value. With `count = 2`, the call needs 45 credits.
2. The first helper gets exclusive access to the array for the duration of its call. Its scan reads the visit limit once. The returned word belongs to the owning function's frame. The loan has ended, so the second helper can borrow the same array.
3. The empty arm passes the array through. The other arm acknowledges alerts in the same window. Both arms return one array, and neither can grow it. The pool binds the returned owner under a new name.

The resource proof covers both arms. The [executable check](../tests/limited.py) also verifies the contents, including an alert outside the window. A resource contract alone would allow many different updates.

## Which rules apply when?

| Question | When V answers it | Consequence |
| --- | --- | --- |
| Is this call well formed? | When linking, including skipped pool branches | The target, argument and result shapes, literal ranges and alias rules must agree. |
| Can the library meet its promises? | When checking the definition, including unused functions and all match arms | Every advertised grant, bound or exit guarantee needs evidence. An inconclusive proof can reject a sound program. |
| Does this pool have the right handles and funding? | During preflight of the selected path through a closed pool | A missing live handle, insufficient steps or too few frames is an error. A recovery arm cannot catch it. |
| What happened to the resources? | At the operation's exit | Charge work, account for held credits and retained storage, and release the unused balance. A later call can use the refund available at its boundary. |

For example, `let (a, b) = call exchange(a, b);` can reuse both names because transfer consumes the inputs before binding outputs. An input pair `(a, a)` or an output pair `(b, b)` is invalid even in a skipped fallback. Whether a distinct `a` is live depends on the selected path. A stream can read the same array twice through shared inputs. Its mutable destination must be distinct from both. [Owner tests](../tests/owner_alias.py) and [stream tests](../tests/word_scope.py) exercise these differences.

## What crosses each boundary?

| Boundary | What the caller supplies | What it gets back |
| --- | --- | --- |
| [Word helper](Language.md#returning-early-from-a-word-function) | Word arguments evaluated once and the inferred upper price | One word. Metered callers recover savings after settlement. Neither the answer nor a particular saving is guaranteed across replacement. |
| Pool to array `fn` | One exclusive array, optional shared readers, words by value | The loans end. Success may carry a word. Refusal preserves the destination and has no result word. |
| Array helper to array helper | The current destination and evaluated word arguments | Fixed helpers can run after edits. Propagating a possible refusal requires an unchanged destination on that exit. |
| `own fn` to array helper via `borrow` | The required array or product of owners | A fixed loan returns its array and can bind a word. A growing helper returns `loan(array)` or delivers its word in the success arm of `then word`. A preallocated one-reader stream can return `loan(array, array)` or deliver its word the same way. Report loans distinguish `ok` from `short`. |
| Owning call | A linear input shape and word operands | The declared output shape, possibly a named exit carrying owners and obligations. A caller must account for every component. |
| Pool to job | A slot and a private step balance for a register worker | Dispatch or cancellation releases the slot. Reserving a slot supplies no work credits by itself. |

[Terminals](Terminal.md) use the register language and check each handler against a fresh budget. Pools describe finite schedules. An owning library can encode suspension by returning a private state and consuming it on a later call. V has no general operation to suspend an arbitrary call stack. See the [telemetry implementation](../trials/06-telemetry/development/README.md).

## Words and declarations

Put `use` imports at the top of a library file. In a pool program put them **inside** the pool block, before its declarations. An optional [export list](Language.md#files-and-checking) in a library comes immediately after its imports. A pool or library can then interleave types, owning functions, array functions and stream contracts. Pool operations follow the declarations. Define dependencies first within each family. Array helpers are checked before owning bodies, so an owning function can borrow a helper written on either side of it. This ordering keeps the call graph acyclic.

Array word parameters are private copies. A `let` or a `state` field adds a mutable word to the frame, initialized in declaration order. Grouping words under a name adds no allocation. A scan item, search variable or index cursor cannot hide an array, a word or a group of fields. A visit limit may read a field such as `scan.count`. Changing it inside the loop affects subsequent reads of that word and leaves the current scan's endpoint fixed.

Owning functions can use those word operators in immutable locals, conditions and instruction operands. In the [print queue](../trials/10-print/development/scalar.vlib), `word appended = after - before;` uses two length snapshots. The permits array is borrowed only to search for a permit and consume it if found. The [shared scalar evaluator](../V/WordExpr.lean) decides which operands need words and evaluates both arms of `select`. Array frames resolve names to word readers. The owning checker carries proofs of bounds over every input. Pool preflight can use the actual length and value in its store. This is why `len(a) + 1` can pass on a concrete small array but `len(self) + 1` needs a bound on the length in a reusable owning function.

All pool array calls use one argument, delivery and recovery path. The underlying loan proofs still differ. A stream must obtain its shared readers from the store after removing the destination, and its published debit can exceed the actual work. A single-array call has no such readers and returns its exact unused grant. An owning call transfers a typed input and can return private credits inside a different type. Both kinds pay for argument evaluation before entry.

A stream's leading guard can also read a field. If it needs the private frame, V initializes that frame before the tests. The caller can rely on the published ceiling. A private index cannot be used as a public argument position. A capped append contract names an incoming word and requires evidence about preallocation and refusal. A two-reader report loan requires a write on every success. An early return can skip that write, so a guarded report can be called directly but cannot supply that loan.

### What changes when a word expression becomes a function?

[Named word functions](Language.md#word-functions) share a [closed evaluator](../V/WordLink.lean) in all three contexts. The caller resolves each argument before entering the function. The callee sees only a vector of words. The checked cost theorem adds the function's ceiling to the argument prices for any argument list. The same body can run with zero pool frames or as part of an existing visit.

Extraction can change the price. `double(x + 1)` costs seven with the four-step definition in the reference. Writing `(x + 1) + (x + 1)` also costs seven, for a different reason. An unused argument still contributes its evaluation cost. A returned value can lose a tighter symbolic range that an owning expression had before extraction.

[Pool preflight](../V/Transfer.lean) first checks that the operand work fits, then reads the values to quote the dependent call. The combined call gate still includes those reads. Only the final receipt charges them. [Tests](../tests/word_functions.py) cover a deep chain, a skipped pool arm with an invalid call, an unused count that cannot fit a word and a private dependency with the same name as a client function.

### Did the report get written?

The [heartbeat scanner](../examples/library/heartbeat.vlib) merges two readers and writes four fields into an existing report. Suppose an enable flag can skip the scan. A leading return in the stream yields `ok`. This can happen even when the report has no initialized fields. The [owning policy](../examples/library/heartbeat-policy.vlib) tests the flag first and borrows the unguarded scanner only when enabled. It exposes the decision with ordinary named exits.

Run `lake exe v check examples/library/heartbeat-policy.vlib` to inspect the guarantees. The [comparison](../tests/heartbeat.py) uses seven timestamps and checks the data, all three owners, the exit and the receipts. The table includes pool dispatch and stops before the client unpacks the result.

| Request | Direct guarded stream | Work | Owning policy | Work |
| --- | --- | ---: | --- | ---: |
| Disabled, empty or populated report | `ok` | 13 | `Skipped` | 3 |
| Enabled, empty report | `full` | 4 | `Short` | 8 |
| Enabled, six initialized words | `ok` | 290 | `Written` | 294 |

The guarded stream initializes its local words on the skip path. The owner avoids this cost and pays for matching and wrapping on the enabled paths. A report can already contain the four words the scanner will write. Comparing arrays after the call cannot distinguish that case from a skip. The test makes each expected exit observable by reversing the two readers in that arm alone.

Try `lake exe v explore examples/library/heartbeat-policy.v --draw 356,357`. This [client](../examples/library/heartbeat-policy.v) makes all three requests in order. The last one needs 301 free credits on entry and spends 294. An opening draw of 356 leaves just 300 at that point. With 357, [the run](../examples/library/heartbeat-policy.out) finishes with two credits left after cleanup.

The public flag makes this factoring possible. A guard that depends on private state stays inside the helper. V reports that the write may be skipped and disallows borrowing that helper as a guaranteed commit.

## Can a checked position move between arrays?

A position belongs to the buffer that passed the check. In [matrix multiplication](../examples/library/matrix.vlib) the outer destination position stays available during the inner traversal. Two further checks supply positions for the left and right inputs. Only a complete dot product writes the destination. Missing input words leave that cell unchanged. The [regressions](../tests/indexed_inputs.py) also try using a position with another buffer and writing to a reader.

[Block rules](../V/ArrayControl.lean) handle conditions, returns and shared suffixes in both fixed edits with readers and element scans. The former carry checked positions. The latter expose one live element. An append-capable tail separately tracks permission to spend one reserved slot. A stream that can emit still needs to plan space before it edits the destination.

## Which paths reach the next statement?

The [counter library](../examples/library/counters.vlib) checks the amount before checking a bucket. [Reversing the checks](../tests/ordinary_blocks.py) gives the same data and a different receipt. With a zero amount and a valid bucket the original pays four steps and the reversed version pays six. With a nonzero amount and an absent bucket those charges exchange places.

A [single-array branch](../V/ArrayChecker.lean) passes the current edit permission to each arm. A push consumes that path's spare slot. A return finishes that path. The remaining paths check their common suffix with the permissions they still have. Inside a scan the same control flow operates on the current element, so it cannot reborrow the array. A stream's planning pass also has to predict output length and allocation before editing. Its restricted guards remain separate.

## Who chooses the next position?

A standalone `if index` and a probe inside `repeat` share the [word address check](../V/IndexGuard.lean). Both use the same block checker. In [sample drops](../examples/library/sample-drops.vlib), a nested test chooses a reference reading or a baseline. The following store can still use `current`. It cannot use `following`, which exists only inside the successful arm. A saturated sample takes `next;` and skips the store. Addresses acquired in a visit expire on its `next;` or `break;`. An inner `repeat` keeps the outer bindings because every inner step preserves the initialized length. Earlier edits survive either decision.

Standalone blocks end for free. A visit must eventually choose a direction or stop, and that decision costs one step. The [regressions](../tests/join.py) compare the factored and fully expanded versions under `repeat`, `descend` and `ascend`. They check access order, results, grants, charges and refunds.

[PathRules](../V/IndexChecker.lean) separates address and advancement evidence from the common [branch and cost rules](../V/IndexPath.lean). A tree walk requires a natural successor that shrinks the remaining search space. This proves completion. A bounded visit may follow an arbitrary word, even one that points back to itself. The count bounds the work. [Path compression](../examples/library/links.vlib) handles a cycle by exhausting its read pass and skipping the write pass.

## Can a helper perform the store?

Yes. Extract the final store from [sample drops](../examples/library/sample-drops.vlib) into a [fixed helper](Language.md#keeping-a-checked-position-across-a-call). The visit already advanced `position`, so it passes `position - 1`. The helper checks this offset for itself.

```v
fn writeAt(mut array a, word pos, word value) steps infer {
  if index i = pos in a { store a[i] value; }
}
```

The caller can now use `call writeAt(samples, position - 1, dropAmount(sample, reference));`. On `[20, 6, 4294967295, 7, 4, 0, 30]` with baseline 3, the saturated reading skips its store and zero ends the traversal. Four stores leave `[14, 0, 4294967295, 3, 4, 0, 30]`.

| Version | Body grant | Reserved | Spent | Returned | Frames |
| --- | --- | ---: | ---: | ---: | ---: |
| Original inline calculation | `32*n + 10` | 234 | 162 | 72 | 1 |
| Pure `dropAmount` | `33*n + 8` | 239 | 164 | 75 | 1 |
| Also call `writeAt` | `40*n + 8` | 288 | 192 | 96 | 2 |

Removing a temporary saves two steps once. Calling the pure helper adds one per store. Calling `writeAt` adds seven more per store. The offset costs three, dispatch costs one and the helper spends five. Subtract the two ticks previously paid for the address and write. The table excludes the outer dispatch. With inlining, V drops the inner dispatch and one frame, giving a grant of `39*n + 8`.

[Link compression](../examples/library/links.vlib) already has the position in a word. Its store needs only five extra steps. On `[1, 2, 3, 3]` from position 0 it performs two stores, increasing work from 98 to 108. Run `python3 -B tests/sample_extract.py` to compare the two extractions, including the full order of indexed reads and writes. The [scope tests](../tests/index_call_scope.py) cover independent private helpers with identical spellings, shared readers, nested visits, invalid calls and a reserved append slot.

**Would a trace alone catch the wrong answer?** On `[9]` with baseline 3, `writeAt` should leave `[6]`. Change its store to `store a[i] 0;` and the result is `[0]`. Both versions load position 0, store to position 0 and spend all 48 reserved steps. The [test](../tests/sample_extract.py) checks the final words separately.

### Count a call that runs and one that is skipped

The [shipping program](../examples/library/shipping.v) starts with bins containing 8 and 17 units. It ships full boxes of six from bin 1, then tries missing bin 2. The helper leaves five loose units and returns the old count of 17. Reading the same position after the call gives five, so the caller reports 12 shipped. The [trace](../examples/library/shipping.out) shows the stock stays at `[8, 5]` on the miss.

| Bin | Result | Reserved | Spent | Refunded | Work with dispatch |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 12 | 28 | 28 | 0 | 29 |
| 2 | 0 | 28 | 10 | 18 | 11 |

Both paths spend ten steps initializing two words, checking the position and returning the difference. The hit adds one argument read, one dispatch, 13 helper steps, one result assignment and a two-step load. The helper spends two on initialization, two on the probe, two on the load, five on the store with remainder and two on return.

Setup spends six. Both calls need 29 available and two frames at entry. The second call refunds 18, enough to pay for the drop. That makes **64 steps of opening credit** and **47 steps of work**. The [body receipts](../TestSuite/ArrayCalls.lean) also show the miss uses no child frame. The last command should fail at the second call.

```sh
v=.lake/build/bin/v
file=examples/library/shipping.v
"$v" trace-index "$file"
"$v" funding "$file"
"$v" check "$file" --draw 63
```

Look for `load 1`, `store 1`, `load 1` in that order. The [Lean proofs](Verification.md#follow-a-call-inside-a-visit) explain why the helper can change the data and the caller can safely reuse its position.

### Extract a helper from an amortized loop

The [meter program](../examples/library/stride-edit.v) stores pairs of meter IDs and pending counts. On `[11, 9, 25, 4, 38]`, predict the result before opening the [trace](../examples/library/stride-edit.out). The helper `clearAt` returns each old count and clears its slot. The caller collects `9 + 4 = 13` and leaves `[11, 0, 25, 0, 38]`. The last ID has no count yet.

| Version | Body grant | Reserved | Spent | Opening credit | Frames |
| --- | --- | ---: | ---: | ---: | ---: |
| Load and clear in the loop, amortized | `11*n + 17` | 72 | 61 | 90 | 1 |
| Call `clearAt`, amortized | `17*n + 17` | 102 | 83 | 120 | 2 |
| Call `clearAt`, ordinary `repeat` | `33*n + 8` | 173 | 83 | 191 | 2 |

The original visit costs 22 steps, including five to load and clear. The call costs 16 for the same edit. It pays three for `pos + 1`, one for dispatch, 11 inside the helper and one to bind the result to `count`. A full visit now costs 33. Each continuing visit advances `pos` by two, so the [amortized price](Resources.md#amortized-visits) allows `ceil(33 / 2) = 17` per word. Locals, loop setup and return cost eight. Breaking at the lone ID costs nine. Two full visits therefore spend `8 + 9 + 2*33 = 83`. Opening credit covers 17 for array setup, one for dispatch and the body grant. The refund pays for the final drop.

[Lean checks the extraction](Verification.md#check-the-whole-meter-loop) for every input array and starting position. The proof compares the two linked bodies. Budgeting a whole pool still needs a separate check.

**Collect twice.** Change the helper to `store meters[i] count;`. Both versions return 13 on the first call. Across two calls they access the same slots in the same order and spend 186 steps including setup and cleanup. The correct second result is zero. The faulty helper collects 13 again. Run [`python3 -B tests/stride_edit.py`](../tests/stride_edit.py) to check the predictions and both outcomes.

## Following a refusal across calls

The [ingestion example](../examples/library/ingest.v) starts with a full two-word log, a pending packet ID and a decode buffer. Seven of nine cells are occupied. Growing the log needs a four-cell replacement, so the first attempt fails. The log and pending ID survive. Releasing the decode buffer frees two cells. The retry succeeds, appends the sample once and removes the pending ID.

The [tests](../tests/ingest.py) compare four ways to make this request. These are the first call's charges, including dispatch and excluding later pool operations.

| Caller | How it observes refusal | Credits required | Spent | Returned |
| --- | --- | ---: | ---: | ---: |
| Direct pool call | `else` runs, without a result word | 8 | 4 | 4 |
| Array wrapper using `try call` | Propagates refusal to the pool | 15 | 9 | 6 |
| Owning wrapper using `call` | Matches `full` and keeps the ID | 12 | 9 | 3 |
| Same wrapper using `call contract` | Matches `full` and keeps the ID | 12 | 9 | 3 |

The same operation on sample zero succeeds without resizing. Its direct call returns the word zero and spends the same four credits as refusal. A caller must use the exit to decide whether to acknowledge the packet. Neither the charge nor the absence of an append determines that decision.

The [two owning proofs](Modularity.md) use different evidence. The linked caller verifies a grant of `capacity + 16`. The public contract only supports `capacity + 22` for this caller. Both execute the same code and have identical traces in all five scenarios. See [growing array loans](Ownership.md#growing-array-loans) for how the helper returns its owner.

### Where does a returned word live?

| Caller of a growing helper | Success | Refusal |
| --- | --- | --- |
| Array function using `try call ... into w else return;` | Assign an existing mutable frame word | Return the unchanged destination and propagate refusal |
| Owning function using `borrow ... then word w` | Bind an immutable word in the success block after restoring siblings | Enter the fallback with the original owners and no `w` |
| Pool using `call ... then word w` | Allocate a named word cell that must eventually be consumed or dropped | Enter the fallback without allocating that cell |

All three use the same helper completion. A word in the current frame cannot outlive its scope. A pool handle can survive a block and occupy storage across calls. A bare owning loan can be passed on as an owner, but it retains only the exit and the owners. The [journal client](Ownership.md#using-a-word-only-on-success) shows where a zero result and refusal lead to different updates.

For a [stream returning a word](Ownership.md#returning-a-word-from-a-stream), the loan input is the pair of destination and reader. The pool and the owning caller follow the same success rule. The owning caller can use the word while all other owners remain live, even when a sibling holds credit for later cleanup. The final helper runs on the actual destination, including after an empty successful batch. An allocation refusal invokes neither the visits nor that helper.

## Failure, work and estimates

An ordinary `return` succeeds, preserving writes so far. A failed `try reserve` or propagated `try call` selects refusal. The [borrowed update](../examples/borrow.v) spends two steps on a refused resize plus one on invocation. The caller can drop scratch storage and retry with the remaining credits. Refusing an allocation does not undo the work of checking it.

A call must be funded before entry. A more precise estimate can admit additional callers. It does not change the operation's charge once admitted under the same execution rules. For example, testing a parameter or its initialized copy can yield different reservations. Both versions of an ordinary emitting stream pay once for initialization on refusal and twice on successful planning and writing. [Tests](../tests/word_scope.py) compare charges, exits and contents separately from reservations.

Inside an owning function, `call` can use facts about the linked provider. [`call contract`](Modularity.md) limits the proof to advertised guarantees. Exchanging providers may change actual work, returned data and the path a closed pool takes. A promise about available space on one owner belongs to that owner. An aggregate cell count cannot establish it. See [resource flow](ResourceFlow.md), [funding](Funding.md) and [ownership](Ownership.md).

To preserve progress across replacements, [publish a free-cell allowance](Modularity.md#publishing-progress). The same grant, frames and allowance then suffice for [both typed compositions](Modularity.md#composing-a-funded-caller). Without this clause, the checker uses the selected implementation's storage requirement even at a contract call. A funded call can return `full` and charge for the attempt. Its caller must still handle that exit.
