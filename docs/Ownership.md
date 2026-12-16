# Can a call return unfinished work?

**Yes, in V source.** The [ticket library](../examples/library/tickets.vlib) defines a private representation, exports named exits and gives clients the choice of when and how to resolve a request. The [first client](../examples/tickets.v) holds two requests at once. The [second](../examples/library/tickets-retry.v) retries only after refusal. The [third](../examples/library/ticket-routing.v) changes the exit names and passes the result through an identity function. The [padding client](../examples/library/padding.v) publishes a cheaper zero-count case. These are development examples written alongside the compiler.

```sh
lake exe v check examples/library/tickets.vlib
lake exe v trace examples/tickets.v
lake exe v trace examples/library/tickets-retry.v
lake exe v check examples/library/ticket-routing.v
lake exe v trace examples/library/padding.v
```

## The public interface

```text
linear Ticket { Run(pending); }
exits Attempt { Ready(Ticket); Refused(array); }

own fn begin(array, word n) returns Attempt {
  reserve n;
  match {
    ready { wrap Ticket.Run; wrap Attempt.Ready; }
    refused { wrap Attempt.Refused; }
  }
}
```

Both declarations introduce nominal types. Each case carries one owner or a product of owners. Only functions in the declaring file may use `wrap`. A `linear` declaration also hides its cases from external matches. An `exits` declaration publishes the case names and payload types for exhaustive matching. Canonical file paths identify library boundaries. A client can construct its own wrapper around an imported ticket without opening the ticket.

An `own fn` body has one current ownership context. An empty block passes it through. A call transfers it to an earlier function along with zero or more word values. A match consumes the sum and gives each arm its payload. All arms must yield the same type, and that type feeds the next instruction. The checker examines every arm and every function even if unused. Types may refer to earlier types. After imports, declarations can be interleaved with array helpers. The linker checks array helpers first, so a loan may name a helper written earlier or later in the file.

At the pool boundary, `let t = call begin(a, 2);` consumes `a` and binds the returned `Attempt` to `t`. The result may reuse the input name. A distinct destination must be free. The pool checks live handles along the selected path. It allows moves, rejects access through the consumed name and forbids dropping a wrapped owner even when it holds zero credits. All owners must ultimately close.

## Funding repeated reservations

The [batch library](../examples/library/reservation-chain.vlib) tries to append a run of sevens. A refusal leaves that attempt's input unchanged. Each wrapper calls its predecessor twice, so `eight` makes eight attempts. It proves an entry grant of `capacity + 24*width + 39`, an extra cell bound of `2*capacity + 24*width` and four frames. Its progress clause allows zero free cells. Progress means every attempt can reach a normal exit if funded. All eight can refuse.

The [client](../examples/library/reservation-chain.v) starts with `[41]` in one slot and requests two words per attempt. The grant bound gives 88. This particular run needs 53 at the call, spends 47 and returns six. The pool also needs three steps to create and seed the array. One of the six returned steps pays for the final drop.

```sh
.lake/build/bin/v check examples/library/reservation-chain.vlib
.lake/build/bin/v trace examples/library/reservation-chain.v
.lake/build/bin/v funding examples/library/reservation-chain.v
```

**More cells can require more steps.** These are the [measured minima](../tests/core_language.py) when the first draw is adjusted to each cell limit.

| Pool cells | Successful appends | Final length | Call needs | Call spends | Call returns | Minimum first draw |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 0 | 1 | 41 | 39 | 2 | 44 |
| 5 | 1 | 3 | 46 | 42 | 4 | 49 |
| 15 | 2 | 5 | 53 | 47 | 6 | 56 |
| 19 | 5 | 11 | 70 | 58 | 12 | 73 |
| 37 | 8 | 17 | 75 | 75 | 0 | 79 |

At 15 cells, the third request would need a header, six old slots and twelve new slots at once. It refuses. At 19 cells the copy fits and two further appends reuse its spare slots. Keeping the draw at 56 now fails inside the call. The first failing gate asks for 61 with 53 available. The largest gate on the fully funded path asks for 70. Those are different questions. At 37 cells all eight attempts fit, so the call returns nothing and the drop determines the minimum.

The [amortized proof](CoreLanguage.md#a-bound-that-survives-a-chain-of-calls) follows the same owner across linked calls. A `call contract` can carry the same proof through [a published pair of bounds](Modularity.md#repeating-a-call-through-a-contract). The direct provider publishes two steps more per attempt than it needs so a ticket provider can replace it. The eight-call grant then rises from `capacity + 24*width + 39` to `capacity + 24*width + 55`. Unsupported compositions still use the ordinary bounds. The checker rejects an inferred ownership summary with a coefficient wider than 4,096 bits before publishing it. No coefficient is truncated.

## Paired owners

A function can consume and return a binary product of owner types. Components can themselves be products. Parenthesize nested pairs explicitly. A constructor in a `linear` declaration can hide several independent owners behind a single name.

```v
linear Bundle { Both(array, array); }

own fn pack(array, array) returns Bundle {
  wrap Bundle.Both;
}

own fn unpack(Bundle) returns (array, array) {
  match { Both {} }
}
```

In a pool, `let bundle = call pack(a, b);` consumes both names. The caller can later write `let (a, b) = call unpack(bundle);`. A pair introduces no additional cell. Each array still has its own header, capacity and contents. A nominal wrapper remains a single handle even when its private payload contains a product.

[Binding patterns](../V/OwnerPattern.lean) check the public shape and require distinct names on each side of the call, even in a skipped branch. On the selected path, the checker takes every input before installing any output. An output can reuse a consumed name and must be fresh in the remaining store. [Pool tests](../tests/owner_alias.py) cover repeated names inside nested pairs and reuse across the call. The [transfer](../V/LinearTransfer.lean) proves that successful installation replaces just these leaves and includes temporary storage in the peak.

`first { ... }` and `second { ... }` run a block on one component. Each costs one step plus its body and adds no frame. The block can change the selected type. [The framing proofs](../V/LinearPair.lean) keep the sibling unchanged, including its cells and private credits. The estimate uses the whole incoming footprint minus one as its capacity variable. For two arrays that is the sum of both capacities plus one header. This can overestimate a single component's cost. The concrete operation still sees only the space left after accounting for both owners.

Use `reorder (x, (y, z)) to ((z, x), y);` to regroup a product. The source pattern names each leaf of the current product once. The target must use those names exactly once each. Names are local to the instruction. A nominal owner moves intact, even if it hides a pair. The [compiler](../V/LinearReorder.lean) checks a permutation of the named bindings and derives preservation of cells and held credits. Rearrangement costs one step, zero extra cells and no additional frame. The [reservation test](../tests/focus.py) swaps a live ticket with another array and spends its three private credits after the swap.

`match first` and `match second` inspect a tag for one step. Each arm receives the selected payload paired with the other owner in its original position. The [distribution rule](../V/LinearDistribute.lean) preserves both resources and records the possible tags of the selected row up to the flow limit. Larger rows use a conservative summary. Private constructors remain private when nested.

The [stereo library](../examples/library/duplex.vlib) uses this distinction to acquire two channels. If the left request fails it skips the right. If only the right fails it cancels the left. Both refusals preserve the initialized samples. Cancellation can keep the larger allocation acquired on the left. For two one-word arrays at capacity one and a request for two new samples per channel, the [tests](../tests/duplex.py) observe the following.

| Available pool cells | Reservation outcome | Liquid grant | Spent | Returned | Held | Peak cells |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 6 | Left refused | 7 | 6 | 1 | 0 | 4 |
| 8 | Right refused, left cancelled | 14 | 12 | 2 | 0 | 7 |
| 9 | Both ready | 17 | 11 | 0 | 6 | 9 |

The [print client](../examples/library/spool.v) uses a nested product for three outstanding requests. It releases the original first, retracts the spare, then finishes the archive. Held credits fall from nine to six, three and zero.

### Named owner slots

The [median reader](../examples/library/median.vlib) opens an even-sized median state. It now holds a pair of heaps and a separate report. Name that layout once and use the names in both arms.

```v
owners ((lower, upper), report);
word present = min(len(lower), 1);
if present {
  borrow lower.rootOr(0) into low;
  borrow upper.rootOr(0) into high;
  first { wrap Median.Even; }
  call publishMiddle(low, high);
} else {
  first { wrap Median.Even; }
  wrap Reading.Empty;
}
```

`owners` partitions the current product into disjoint named slots. Show the top pair and choose whether to name each component as a unit or expose its children. In [sample capture](../examples/library/sample-capture.vlib), `owners (batch, receipt);` lets a stream borrow the log and readings together as `batch`. Declaring `owners ((log, readings), receipt);` instead gives separate access to each array. A slot cannot overlap another slot. Pool bindings and `reorder` still require every visible leaf. A nominal type counts as one leaf until an authorized match exposes its payload. Keep labels distinct and leave `first`, `second` and `self` for positional paths. Labels and local words have separate scopes.

- Use a label in `len(lower)`, a projected loan, `focus lower { ... }` or a checkpoint such as `checkpoint spare report >= 1;`. A label at the root or one level down can also select a `match`. Use `focus` to match deeper inside a product when only that component needs to change.
- A label names a **slot**. In the [journal example](#using-a-word-only-on-success), `focus index` changes that slot from an array to a tagged result. The next statement can `match index`. The focus body sees only its own component. It cannot access the sibling by name.
- Word bindings, checkpoints, fixed bare borrows and `borrow ... into` keep the labels. A fallible bare borrow returns a sum. Match it before projecting components and name each payload as needed. Both arms of an `if` or a `then word` loan inherit them. They survive the join only if both arms preserve the named slots. New labels inside a branch stay local.
- After a change of layout, declare the new pattern explicitly. For example, after `reorder (a, b) to (b, a);`, write `owners (output, input);` if the original order was input then output. The old names expire even for two arrays of the same type. Whole-owner calls, saves, takes, scratch scopes and matches also end the old scope. A match arm can give its payload fresh names.

The declaration costs no steps, cells or frames. Selecting `lower` for a loan costs the same two projection steps as `first.first`. The [lookup proof](../V/OwnerLabelProof.lean) connects each resolved path to the corresponding value in the flattened pattern for every input, including a group held in one slot. The [tests](../tests/focus.py) compare positional and named traces for every binary grouping of two to four arrays and independently calculate the expected updates.

## Borrowing an array function

Inside an `own fn`, `borrow encode(previous);` lends the current array to a fixed-length helper. The owner gets the edited array back at the same length and capacity. The bare form discards any returned scalar. The helper cannot retain a reference or suspend the loan. Fixed-length calls preserve existing facts about spare capacity. A bare fixed-length loan on one buffer also preserves the [amortized analysis](CoreLanguage.md#which-calls-can-use-it) when its chosen price is a constant or an affine expression in the word arguments. A loop bounded by a word can meet this condition even when a full scan cannot. The [Lean receipt](../V/LinearLoan.lean) covers the returned buffer, frame depth, exact refund and zero extra cells.

### Keeping a returned word

`borrow helper(args) into name;` requires a fixed-length helper declared `returns word`. It binds the exact returned word in the remainder of the current block. The edited array is available immediately. The helper evaluates once. The full loan grant comes first, then the guaranteed refund can pay for the one-step binding and later instructions. The binding shares the enclosing frame and occupies no owned cells. Shadowing a parameter or local is rejected. A binding inside a focus or match arm ends with that block. Growing and stream helpers have distinct failure exits and cannot supply a word through this form.

The [checksum repair](../examples/library/checksum-repair.vlib) passes a wrapping residual to a second helper. The [signal review](../examples/library/signal-review.vlib) uses a zero test to select a private constructor. Two reviews coexist until a background value arrives. Finishing one costs 25 steps to subtract the background. Finishing the other costs two to return a saturated block unchanged. Cancellation of either variant costs two steps in one frame. The decision persists in the tag. The word itself expires when the block ends.

A reading can also control how much storage a caller requests. The [test](../tests/loan_results.py) uses the first word as a repetition count. The fixed-length helper returns zero for an empty array.

```v
own fn expand(array, word limit, word sample) returns array
prove { grant <= capacity + limit + 14, frames <= 2; } {
  borrow firstValue() into value;
  word count = min(value, limit);
  reserve count;
  match { ready { fill sample; } refused {} }
}
```

The general grant covers even a header of 4,294,967,295. Both orders of the minimum prove the same limit. With a limit of three and a single maximum header, six pool cells admit the three extra samples. Five cells cause refusal and leave the array intact. Without a clamp, a returned word can request the entire word range, and the same proof clause fails.

### Using a result across owners

A projection on the helper name identifies the array to lend. In the [backfill library](../examples/library/backfill.vlib), the last reference reading fills only the trailing gap on a different channel.

```v
own fn backfill(array, array, word fallback) returns (array, array)
prove { extra_cells <= 0, frames <= 2; } {
  owners (reference, samples);
  borrow reference.latestReading(fallback) into value;
  borrow samples.fillGap(value);
}
```

The helper sees one mutable array. The [framing rule](../V/LinearPair.lean) restores each pair with its sibling intact before binding the scalar in the caller's block. Every projection costs one step, including each part of a nested path such as `first.second`. No allocation, second evaluation or additional frame is needed for the path. A path traverses visible products only. A match must expose a wrapped payload first.

When the caller discards the result, the dotted form expands to ordinary focus blocks. With `into`, [the same framing operation](../V/LinearLoan.lean) carries the word out of the selected component. This is why `first { borrow latestReading(fallback) into value; }` still scopes the word to that inner block. The [tests](../tests/loan_results.py) also use a mutating helper and check both the changed leaf and its untouched sibling.

### Growing array loans

When a helper can reserve space, the loan returns `loan(array)`. Its two exits are `ok(array)` and `full(array)`. An ordinary early return counts as success, including a return before the reservation. A failed reservation returns the original contents, length and capacity. Both exits return the exclusive owner. A caller can match immediately, forward the result or store it inside another linear type.

The [ingestion library](../examples/library/ingest.vlib) treats zero as a heartbeat. The helper returns the accepted sample on success. The owning adapter needs only the status.

```v
own fn tryReading(array, word sample) returns loan(array)
prove {
  grant <= capacity + 14, extra_cells <= 2*capacity + 1, frames <= 2;
  on full extra_cells <= 0, growth <= 0;
} {
  borrow appendReading(sample);
}
```

A plain `borrow` discards a returned word. The unconditional `into` form requires a value on every exit and is unavailable here. To use the value inside an array helper, [`try call`](Resources.md#word-results-and-early-exits) binds it on success and propagates refusal. To keep the word inside an owning function, use [`then word`](#using-a-word-only-on-success). To handle just the exit, match the loan. The [caller](../examples/library/ingest.v) removes a pending packet ID only on `ok`.

```v
own fn submitReading(array, array, word sample) returns (array, array) {
  first { call contract tryReading(sample); }
  match first {
    ok { second { trim 1; match { ok {} short {} } } }
    full {}
  }
}
```

### Using a word only on success

The [journal index](../examples/library/journal-index.vlib) appends a record to the first array and uses the returned check word to update the second. The helper computes the additive inverse of the new sum modulo 2³². A correct answer can be zero.

```v
owners (journal, index);
borrow journal.appendRecord(item) then word check {
  focus index { commit(check); }
  match index {
    ok { wrap JournalUpdate.Indexed; }
    short { wrap JournalUpdate.Unindexed; }
  }
} else {
  wrap JournalUpdate.Full;
};
```

The helper runs once. The loan ends and the caller regains both arrays before either block. Only the success block sees `check`. Both blocks return `JournalUpdate`. A short index keeps the appended record and reports `Unindexed`. A refused append produces `Full` with both original arrays.

```sh
lake exe v explore examples/library/journal-index.v --cells 5,6
```

| Cells | Log | Check word | Call grant | Spent | Returned |
| ---: | --- | ---: | ---: | ---: | ---: |
| 5 | `[4294967289]` | 7 | 29 | 14 | 15 |
| 6 | `[4294967289, 7]` | 0 | 39 | 39 | 0 |

Each projection costs one step. As with a bare growing loan followed by `match`, selecting the exit costs one step. Binding the word costs one additional step on success and uses the existing frame. There is no word on refusal or after the join. A fixed helper also accepts this spelling. V checks both arms for scope and ownership, then uses only the success arm and charges the same as `into`.

The [tests](../tests/loan_completion.py) exercise both outcomes through nested products. They also check a case where an append occupies the last free cell. A following mandatory `save` then fails preflight. The refusal block could run with no free space at all. A progress promise must cover the successful resize as well as refusal.

The [array loan](../V/LinearArrayLoan.lean) uses the same entry grant and execution as a direct pool call. The owner pays a dispatch step and one step per word operand to invoke the helper. The outer owning function also pays its own dispatch. An explicit step budget applies even when the array has a spare slot. The checker uses the general work bound on both exits of a growing helper. Actual work and refunds follow the selected path.

At capacity `c`, a resize can need a replacement block of `max(1, 2*c)` cells while the old block is still live. The [storage proof](../V/Borrow.lean) carries that ceiling through guards, local initialization, forwarding and fallible calls. The ownership summary uses the conservative affine bound `2*c + 1` for both peak and growth on success. A refused loan uses zero additional cells and preserves known spare capacity. A successful loan may have consumed a spare slot, so a caller cannot generally reuse the old spare guarantee.

### Fixed loans with readers

An owner can lend a right-associated product of arrays. The first array is writable and each remaining array supplies one reader, in declaration order. The [fixed loan proof](../V/LinearFixedStreamLoan.lean) returns the entire product with unchanged capacities and lengths. The reader values are unchanged. Distinct owners must be supplied here. At a direct pool call, several read-only positions can instead refer to one handle.

[Split runs](../examples/library/split-runs.vlib) places the smallest values in the first array and the largest in the second. It borrows each array for a sort, pairs opposite ranks and switches the writable side between passes. The first pass stores the wrapping sum of a pair. Subtraction recovers either original word, even if the addition wrapped. Keeping the larger word on the right leaves the smaller one on the left after the last subtraction. The library preserves both lengths and promises progress with zero free cells. The [tests](../tests/split_runs.py) compare the two multisets with a sorted reference.

A plain `borrow` discards a returned word. Use `into` to keep it in the owning frame. The same [delivery rule](../V/LinearLoan.lean) restores any enclosing siblings for single-array and product loans. A preallocated stream with a zero output rate still has its published two-exit interface. Only a fixed edit supplies the single-exit proof.

### Stream loans

A one-reader batch takes the pair `(destination, reader)`. It must have a checked preallocation before edits, one shared reader, at most one output per input word and no extra emissions. A [relay](../examples/library/relay.vlib) can return the resulting built-in `loan` directly.

```v
own fn relaySamples(array, array, word offset) returns loan {
  borrow copyReadings(offset);
}

own fn collectRelay(loan) returns (array, array) {
  match { ok {} full {} }
}
```

The spelling `loan(array, array)` and the original `loan` mean the same two-array result. Only a stream loan can produce it from the two arrays. Both loan shapes use the same [exit and refund rules](../V/FallibleLoan.lean). Their constructors are reserved, so a caller cannot forge success with `wrap`. Both arms regain the two arrays in the same order. The [stream proof](../V/LinearStreamLoan.lean) returns the original reader on both paths. On `full` the destination also stays unchanged and there is no extra storage. On `ok` the peak includes the old allocation while copying. Other components remain live, including their held credits.

After [binding computed arguments](#scalar-expressions), a loan with `j` word operands needs one dispatch step, `j` operand steps and the helper's grant before entry. The enclosing function also pays its own dispatch. A short work budget rejects the program before entering the helper. A short allocation can instead return `full` and release unused work. Pool arguments written as `word name` add one read each outside the ownership grant. Ordinary literal pool arguments add no reads.

In the [log policy](../examples/library/log-policy.vlib), the nine-cell run starts with 57 free steps after setup. The preferred and compact requests each quote 46 body steps. The first spends three and returns 43. The second spends 38. Dispatch, operands, matches and wrapping cost ten more steps. The operation spends 51 and returns six. Across all inputs the inferred grant is at most `15*capacity + 16`. Even two refusals debit at most 16 steps and add zero cells. [Tests](../tests/loan.py) check all three exits and the cost of reducing the grant by one.

### Returning a word from a stream

The [sample capture library](../examples/library/sample-capture.vlib) appends readings until a log reaches its length limit. The batch ends with `return call sumCapturedSamples(log);`. It computes the wrapping sum of the *whole* updated log, including any old entries. The caller owns `((log, readings), checksum)`. It lends the first pair through a capped contract and uses the answer in the other array.

```v
owners (batch, receipt);
borrow batch.captureBatch(limit) then word checksum {
  focus receipt { commit(checksum); }
  match receipt {
    ok { wrap CaptureResult.Captured; }
    short { wrap CaptureResult.MissingChecksumSlot; }
  }
} else {
  wrap CaptureResult.Full;
};
```

Both arms recover both arrays and the sibling. The new word lives only in the success block. A missing checksum slot leaves the log edit in place. A refused preallocation skips the traversal and the final helper. A bare `borrow` discards the word and keeps the usual `ok` and `full` alternatives. Fixed-length visits also work and require no extra cells. Stream results use the two-block form even when growth is zero.

```sh
lake exe v explore examples/library/sample-capture.v --cells 8,9
```

| Cells | Log after the call | Checksum | Grant | Spent | Returned |
| ---: | --- | ---: | ---: | ---: | ---: |
| 8 | `[4294967292]` | 4294967292 | 49 | 8 | 41 |
| 9 | `[4294967292, 4]` | 0 | 58 | 42 | 16 |

The reader stays `[4, 99]` in both runs. The limit of two excludes the second reading. The [successful run](../examples/library/sample-capture.out) spends 59 steps in total, yet needs an opening draw of 75. The public contract makes no promise of those 16 extra credits on success. With 74 the last drop fails preflight. The [tests](../tests/stream_completion.py) check that boundary under two providers, including one that returns a different answer.

A general `emit` script can return a word to a pool. It uses separate planning and writing passes and lacks the single preallocation proof used by this loan. See [batch pricing](Resources.md#a-final-pass-after-a-batch).

### Report loans

A non-emitting two-reader cursor with an unconditional final `commit` can borrow `(array, (array, array))`. The destination goes first. An earlier guard that can return before committing disqualifies the helper. For a public flag, the [heartbeat policy](Interactions.md#did-the-report-get-written) shows how to make the decision in the owner and expose a separate skipped exit. Only a checked report loan can construct the built-in `commit` result. Exhaustive matching recovers all three arrays on either exit.

```v
own fn auditParcels(array, (array, array), word tolerance) returns (array, (array, array)) {
  call summarize(tolerance);
  match { ok {} short {} }
}
```

The [cursor proof](../V/Cursor.lean) checks the initialized length before the walk. On `ok` it writes the indicated fields in order, preserving the suffix, length and capacity. On `short` it leaves the entire destination unchanged and spends two body steps. The [ownership receipt](../V/LinearCommit.lean) proves both readers return in the same order, the operation uses zero scratch, and the grant covers dispatch, operands and body. It also proves that a denied grant prevents entry.

The [parcel scan](../examples/library/parcel-report.vlib) needs two fields. With one word operand and an inferred plan a short call to `summarize` needs five steps including both dispatches. A declared `steps at_most` still requires the published grant before entry. In the [padded test](../tests/loan.py), the zero-operand call on three empty arrays needs 101 steps, spends four and returns 97. The [heartbeat monitor](../examples/library/heartbeat.v) commits four fields. Its [tests](../tests/heartbeat.py) cover unequal readers, ties, empty inputs and short reports with spare capacity.

The [combined audit](../examples/library/audit.vlib) takes `((low, weights), (high, report))` and returns `((report, (low, high)), weights)` on every exit. Callers supply empty shortlists and compute `min(k, len(weights) / 2)`. Those are algorithm preconditions, currently unchecked by the type. The [example](../examples/library/audit.v) keeps a count word live alongside the four arrays.

| Pool cells available | Outcome | Returned shortlists | Report |
| ---: | --- | --- | --- |
| 15 | LowFull | Both empty | [91, 42] |
| 18 | HighFull | Low only | [91, 42] |
| 21 | Ready | Both | [2, 23] |
| 21 with one report word popped | Short | Both | [91] |

Even on early exit, peak credit demand and total work differ. With 15 cells the heap call must enter with 4,575 steps and spends ten. With 18 cells it requires 9,151 and spends 395. Requesting zero pairs on the same seven weights leaves both shortlists empty and spends 41 steps, yet requires 9,179. Both selector calls still reserve the public price. The [regression](../tests/audit.py) lowers each grant by one and checks that entry fails.

The [trace](../examples/library/audit.out) shows a 9,446-step call grant on success. Both selectors require their public grants in sequence on success. The heap spends 1,077 steps inside the call and returns 8,369. The insertion provider spends 1,028 and returns 8,418. The enclosing pool needs 9,487 steps with either provider. The [general price for each exit](ResourceFlow.md) preserves the cheaper `Short` scan through the pair. The `LowFull` exit has a net debit of at most ten and uses zero additional cells. A focused call can still be priced against the whole product, so concrete preflight can be tighter.

### Local words and scratch storage

The [two-owner interface](../examples/library/parcel-audit.vlib) takes care of both preconditions of the four-array audit above. Its input is `(weights, report)`. Each of `Ready`, `Short`, `LowFull` and `HighFull` returns that same pair of owners. The caller can keep the tag or match it. The example unpacks all four the same way to inspect the arrays.

```v
own fn auditWeights(array, array, word k, word tolerance) returns ParcelAudit
prove { when k == 0 grant <= 17, extra_cells <= 0, frames <= 1; } {
  owners (weights, report);
  word count = min(k, len(weights) / 2);
  if count == 0 {
    focus report { commit(0, 0); }
    match report {
      ok { wrap ParcelAudit.Ready; }
      short { wrap ParcelAudit.Short; }
    }
  } else {
    // Acquire two work arrays and run the four-array audit.
    …
  }
}
```

**Reading a length.** Use `len(self)` on an array or follow the current product with `len(first)`, `len(second)` or a longer path such as `len(first.second)`. The path ends at a visible array. Only an authorized match can open a named alternative. The value is the initialized length when the statement runs. Later changes to the array leave the word unchanged.

#### Scalar expressions

An owning function can compute directly with words in its frame. A local lasts for the rest of its block, including nested blocks. It cannot be reassigned or shadowed. The [packet gap logger](../examples/library/packet-gaps.v) uses unsigned wraparound to measure the distance between two sequence numbers.

```v
word distance = current - previous;
if distance <= 1 {
  wrap Gap.Ignored;
} else {
  // Discard stale readings or log the number of missing packets.
  …
}
```

With `previous = 4294967294` and `current = 1`, the distance is three. The logger records two missing packets. The calculation needs no additional frame, allocation or loan.

* Pools, array functions and owning functions share [word operators](../V/WordExpr.lean) and [expression costs](../V/PoolSyntax.lean). Arithmetic wraps at each operation modulo 2³². Division by zero gives zero and remainder by zero gives the dividend. Comparisons produce zero or one. `select(test, a, b)` returns `a` for any nonzero test. Both alternatives must be valid and both are charged.
* Each literal, word read, length and operator costs one step. Binding adds one. The subtraction above costs four steps including binding. The comparison costs three and branching adds one. Both blocks must yield the same owner shape. Only the selected block runs.
* A direct test of a single word name or literal, including `if k == 0` or `if k != 0` in either operand order, takes one step total. These tests retain zero and positive facts about the operand. A computed condition uses a temporary inside the test and generally provides no facts about its inputs.

**Where a count becomes a word.** [Count compilation](../V/LinearCount.lean) keeps lengths, minima and division by a positive literal exact. A literal within range or a word supplies a ceiling. Either side of `min` can bound the result. A bare length has no word bound in the abstract machine. Bound it before binding it or using it in a word operation.

```v
word clipped = min(4294967295, len(self));
word next = clipped + 1;                 // wraps if clipped is the maximum word
word pairs = min(limit, len(self) / 2);  // divide at natural precision
```

V rejects `min(limit, len(self) + 1)` because the addition needs a word before the outer minimum runs. A comparison supplies an upper bound of one. A selection keeps a common ceiling if one arm’s bound covers the other. Subtraction can underflow, so its general ceiling is still the largest word. Use an explicit binding when several instructions need the same snapshot.

**Pricing a computed word.** The [local checker](../V/LinearCount.lean) can also prove a natural upper bound in the caller’s parameters. It adds bounds for sums, scales by a constant ceiling for products and uses `d - 1` for remainder by a positive literal `d`. Remainder by zero keeps the dividend. For example, a helper with grant `capacity + n + 4` called once from a wrapper costs at most `capacity + n + 10` for `n + 1`, `capacity + 2*n + 9` for `2*n` and `capacity + 24` for `n % 16`. These totals include evaluating and binding the argument and entering the wrapper.

[Price substitution](../V/LinearAffine.lean) applies to work, storage, progress and amortized bounds. A natural price may exceed the largest word. The [binding](../V/LinearLocalPrice.lean) keeps that price separate from the operand used in tests. At `n = 4294967295`, the first helper receives zero. If an explicit budget needs the old whole-word ceiling, the compiler tries that derivation too.

**Passing an expression.** A linked or contract call, a loan, `commit`, `reserve`, `fill`, `trim` or `save` accepts a word expression wherever it accepts a word operand. A name or literal passes directly, including inside parentheses. V binds each other operand to an immutable local in source order, before moving the owner or focusing a projected loan. Each occurrence pays the expression cost plus one binding step in addition to the ordinary instruction price. There is no new frame or cell. If the instruction refuses, the caller has already spent the argument work.

```v
borrow first.readAt(min(limit, len(second))) into value;
```

Here `second` is visible while evaluating the argument. Only the first array enters the loan. Inside `first { ... }`, the current array would instead be `self`.

The [frame padding library](../examples/library/operands.vlib) passes a clipped expression to a contract call. The [operand checks](../tests/operands.py) compare its proof, funding and trace with those of the explicit binding on both success and refusal.

#### Editing an owned array

**Writing a prefix.** On a single array, `commit(a, b)` takes one or more word operands and returns `patch`. Its `short` exit costs two and changes nothing, even if unused capacity would suffice. Its `ok` exit costs two plus two per field, preserving the suffix, length and capacity. The [proof](../V/LinearPatch.lean) shares the cursor's field writer. In `auditWeights` above, dispatch, binding, test, focus, two stores with their reads and length check, match and wrap cost `1 + 6 + 1 + 1 + 6 + 1 + 1 = 17`. A short report takes 13.

**Removing words from either end.** On a single array, `trim width;` removes a suffix. Spelling it `trim width from back;` has the same effect. Use `trim width from front;` to remove a prefix and keep the surviving words in order. Both forms return `patch` and retain capacity. A successful trim makes exactly `width` more slots available to this owner. It releases no cells to the pool.

| Request on an array of length `n` | Exit | Steps before the match |
| --- | --- | --- |
| `width > n` | `short`, unchanged | 2 |
| `width == 0` | `ok`, unchanged | 2 |
| Positive suffix that fits | `ok`, keep the first `n - width` words | `2 + width` |
| Positive prefix that fits | `ok`, keep the last `n - width` words | `2 + width + 2*(n - width)` |

The [rolling window](../examples/library/rolling.v) removes the oldest reading and reuses its slot while the pool is full. The front operation charges one read and one write per survivor and one pop per removed word. The gate checks the whole price before the first edit. The [proof](../V/LinearTrim.lean) uses natural indices, including when the length exceeds a word. V counts array cells in its abstract machine. A host evaluating a shared Lean array can incur copy-on-write costs.

The same spare guarantee works from either end. Here is a suffix rollback.

```v
own fn rollbackSuffix(array, word width) returns Rollback
prove { grant <= width + 5, extra_cells <= 0, frames <= 1; on Removed spare >= width; } {
  trim width;
  match {
    ok { wrap Rollback.Removed; }
    short { wrap Rollback.Short; }
  }
}
```

On success the number of pops is bounded both by the width and by the current allocation. V first prices suffix trims by width. If a time claim fails, it can retry with the capacity bound through linked helpers. Each helper still has to verify its own declarations. A `call contract` uses the published price in either derivation. This is a bounded search, so a proof requiring a mixture of the two prices may still need separate helpers with explicit budgets. See the [print queue trial](../trials/10-print/REPORT.md).

The [rollback client](../examples/library/rollback.v) uses the public minimum to refill the suffix even when the pool is full. The [Lean proof](../V/LinearTrim.lean) establishes the exact surviving sequence, spare increase, gates and charges. Literal removals can accumulate a known minimum. A symbolic removal carries its own lower bound. Since a tracked leaf stores a numeric spare count, symbolic removal can lose the earlier retention mark, weakening subsequent estimates.

**Acquiring temporary storage.** A `scratch` block with input `A` tries to acquire one cell for an empty array header. The attempt costs one step. Its success arm starts with `(array, A)` and must return `(array, B)`. The scope spends one step to release the leading array and returns `B`. When no header fits, the mandatory `else` arm runs directly from `A` to `B`. A subsequent allocation refusal inside the block is handled inside that block. Insufficient steps fail the gate, including at cleanup. Neither a local binding nor a scratch block opens a dispatch frame.

```v
own fn replaceIfPossible(array) returns array {
  scratch {
    reorder (fresh, old) to (old, fresh);
  } else {}
}
```

This example releases the old array and returns the new one. The [retained storage check](ResourceFlow.md#which-cells-survive-a-scratch-scope) accounts for the returned component. A grown replacement can escape the scope. The type checks the position and ownership of the array being released. It does not enforce allocation identity. In the parcel library `restoreScratch` puts the two work arrays back in reverse acquisition order. A second header refusal still releases the first. Header and selector refusals use the corresponding `LowFull` or `HighFull` exit. Both preserve the report.

The [trace](../examples/library/parcel-audit.out) starts the call with 12 live cells, reaches 20 and returns to 12. Its 9,465-step grant covers 1,096 steps of heap work and returns 8,369 at settlement. The [tests](../tests/parcel_audit.py) also load the seven weights at exact capacity, reducing peak cells to 19. With a positive limit and a singleton input, execution takes the empty path. Frame admission may still require five frames because it uses only input tags and word facts before reading the length.

### Nested calls through a contract

An ownership function can `borrow` a capped stream using the public name. The [recording library](../examples/library/contract-log.vlib) imports a concrete implementation and publishes its price in the same file. The linker checks the contract before compiling the ownership functions.

```v
own fn recordAttempt(array, array, word limit) returns loan {
  borrow appendLog(limit, 1);
}

contract fn appendLog(mut array log, array samples, word limit, word weight)
  steps at_most 18*n + 3 frames 2 append capped limit on full steps at_most 3 = record_samples;
```

In the [client](../examples/library/contract-log.v), `recordBatch` calls `recordAttempt` twice. The first call refuses a four-word allocation. Its public grant is 75 body steps, of which at least 72 return. The second call uses that refund to try a two-word log. The price of the retry includes the first refusal's debit. It needs the full second grant before entry.

| Nine-cell run | Steps admitted | Steps spent | Returned at settlement |
| --- | ---: | ---: | ---: |
| `recordBatch` with the original provider | 90 | 53 | 37 |
| `recordBatch` without the zero-limit check | 90 | 51 | 39 |
| `recordBatch` with a slower overflow calculation | 90 | 57 | 33 |

The 13 setup steps and four cleanup steps bring the pool budget to 107. All three implementations return the log `[80, 20]` with all three input samples intact. A client with only 106 fails at the last drop. Increasing the published refusal cap to four also breaks the 107-step client, even with unchanged code behind the contract. [Recorded trace](../examples/library/contract-log.out) · [Provider swap and boundary tests](../tests/nested.py)

[Ownership receipts](../V/Owned.lean) keep the preflight debit in `work`, the guaranteed refund in `give` and the additional saving in `extra`. A continuation's gate sees only `give`. The extra savings add across sequential and paired calls. Dispatch, matching and focusing keep the savings with the active receipt. The [pool transfer](../V/LinearTransfer.lean) reports the actual amounts at settlement.

```text
need(f then g) = need(f) + max(0, need(g) - give(f))
spent          = work - extra
returned       = give + extra
held(input) + need = held(output) + spent + returned
```

[Lean proves](../V/NestedSubstitution.lean) that for a fixed entry, changing the provider preserves the gate error or the loan's public exit, grant, guaranteed refund, debit, frame count, final capacity and peak. A later call that depends on the exact output length or contents may still behave differently. The contract bounds the length and makes no promises about the values written.

### Quadratic time after growth

The [ranking library](../examples/library/ranked.vlib) uses two [public selectors](../examples/library/shortlist.vlib) with the same body grant, `77*n*n + 113*n + 7`. The input size `n` sums initialized lengths. A refusal spends at most three body steps and preserves both inputs. Only refusal reaches the second selector, so the [inferred grant](../examples/library/ranked.v) includes one quadratic term plus the retry overhead.

```text
rankJobs grant <= 77*capacity*capacity + 113*capacity + 19
both refused net debit <= 15
```

The general bound uses the incoming ownership footprint minus one. Concrete preflight still uses the helper's length price or the stream's reservation plan. Four jobs and an empty report give `n = 4`, so each selector needs 1,691 body steps at entry. The compact retry needs 1,703 in total. The [heap trace](../examples/library/ranked.out) spends 190 of these. With insertion the same operation spends 160. Both callers must still fund the published grant.

The [forecast library](../examples/library/forecast.vlib) first reserves and fills `count` jobs. Let `c` be the incoming footprint minus one. Keeping the two growth policies separate gives selector size bounds of `2*c` and `c + count`. The checker takes the maximum of the resulting prices. Both fit the following single polynomial. The second clause specializes the calculation to two additional jobs.

```v
prove {
  grant <= 308*capacity*capacity + 154*count*capacity + 77*count*count + 227*capacity + 114*count + 17;
  when count == 2 grant <= 308*capacity*capacity + 422*capacity + 553;
}
```

The earlier analysis combined both policies before squaring, using `2*c + count`. The mixed coefficient fell from 308 to 154 when the alternatives were kept separate. The [regression](../tests/ranked.py) checks both the old and new caps and requires rejection when the new mixed coefficient drops to 153. For two additional jobs, the linear coefficient falls from 843 to 422. These thresholds describe the current coefficient comparison. In the [example](../examples/library/forecast.v), `c = 3` and `count = 2`. The two size bounds are six and five. The actual selector receives four initialized words, so pool preflight uses a smaller grant.

[Loan pricing](../V/LoanPrice.lean) uses `bits(n + k) ≤ n + k + 1` and keeps the resulting coefficients through degree two. [Substitution](../V/LinearTime.lean) replaces each variable in a product with an affine form. Capacity growth stays affine, so repeated calls keep the same maximum degree. [Like terms](../V/TimeTerms.lean) merge, including products in reversed order or with two arguments mapped to the same word. The [compactness test](../Workloads/Hints.lean) doubles a bound 256 times and checks that its six products remain six, then three after identifying two parameters. Costs above degree two are rejected at this boundary. An explicit cap cannot bypass the missing derivation.

### Pricing independent components

For adjacent `first` and `second` blocks in either order, each component uses only its share of the incoming capacity. If those shares are `x` and `y`, then `a*x + b*y ≤ max(a,b)*capacity`. The same argument applies to squares because `x*x + y*y ≤ (x+y)*(x+y)`, and to products of capacity with a shared parameter. Constants and products involving only word parameters still add. [The combined estimate](../V/PairPrice.lean) cuts the [stereo encoder](../examples/library/stereo-codec.vlib) from `18*capacity + 10` to `9*capacity + 10`. Repeating a scan of the same component gets no such discount.

The [compiler](../V/LinearTogether.lean) keeps the earlier sequential estimate if it cannot establish that grant, peak, debit and growth are all no larger with the combined estimate. [Lean proves](../V/PairEquivalence.lean) that the combined execution gives the same receipt or error as the two focused operations for any budget check. Both focus steps remain charged, and the second action sees the first action's returned credits and remaining space.

## Saving words across calls

A library can define its own paused state. Here is the entire lifetime of a single stored word, from the [forward walk](../examples/library/word-walk.vlib).

```v
linear WordWalk { At(cell, array); Done(array); }

own fn startWordWalk(array) returns WordWalk
prove { grant <= 5, extra_cells <= 1, frames <= 1; progress with 1 free_cells; } {
  save 0;
  wrap WordWalk.At;
}

own fn advanceWordWalk(WordWalk, word delta) returns WordWalk
prove { grant <= 30, extra_cells <= 0, frames <= 2; progress with 0 free_cells; } {
  match {
    At {
      take position;
      borrow addAtPosition(position, delta) into next;
      if next == 0 { wrap WordWalk.Done; } else {
        save next;
        wrap WordWalk.At;
      }
    }
    Done { wrap WordWalk.Done; }
  }
}

own fn finishWordWalk(WordWalk) returns array
prove { grant <= 2, extra_cells <= 0, frames <= 1; progress with 0 free_cells; } {
  match { At { take position; } Done {} }
}
```

| Operation | Owner before and after | Fresh grant | Work | Change in held credits | Change in cells |
| --- | --- | ---: | ---: | ---: | ---: |
| `save value;` | `A → (cell, A)` | 3 | 2 | +1 | +1 |
| `take name;` | `(cell, A) → A` | 0 | 1 | −1 | −1 |

These prices exclude surrounding calls and constructors. Saving reads one literal, parameter or local word and initializes one new cell. The third credit pays for consuming it. A missing cell fails pool preflight. There is no refusal branch on `save`. [The progress check](Modularity.md#what-the-compiler-proves) reports one free cell for opening the walk. It proves that advancing and finishing can run in a full pool, since `take` releases the old cell before any replacement is saved. Use a local `word` for an intermediate expression. A stored word can travel independently in a product or inside a private constructor. A pool cannot drop it. Pair it with another owner to consume it.

Taking the cell binds the exact word as an immutable local until the end of the current block. The checker prices uses of an unknown value with the full word range. The [receipt proof](../V/LinearSaved.lean) releases storage before pricing the rest of that block. For instance, two takes followed by two saves can run with zero free cells. The checker subtracts one from the constant part of each storage bound when possible. It conservatively forgets room tests when the owner changes.

The walk starts at position zero. Its helper edits just the checked position and returns the next position on a hit. A miss returns zero. A command after the last edit can discover exhaustion. Finishing earlier consumes the cursor and keeps exactly the edits so far. The walk assumes a word can address the data. Incrementing the largest word wraps to the zero completion signal. The built-in walk below also has a refusal path on opening and uses a native position. For the [same two edits](../examples/library/word-walk.v), the library's advance costs up to 30 credits and two frames versus 11 credits and one frame in the built-in wrapper.

[Segmented delta encoding](../examples/library/segmented-delta.vlib) saves both the position and the preceding original sample. A nonzero command resets the baseline before differencing the next sample. [Telemetry](../trials/06-telemetry/private/README.md) instead saves a pending value so it can mark the preceding slot without loading it again. Both policies live entirely in V. Their invariants are arguments about the library code checked against examples. The compiler proves resource coverage and checked access safety.

## Resumable walks

A `walk` owns one buffer and a position in its initialized range, including the end. The saved position occupies one extra cell and holds one cleanup credit. A paused walk occupies no task slot or call frame. It progresses only when its owner supplies a new call.

```v
own fn openStrip(array) returns opening { start; }
own fn adjust(walk, word delta) returns progress {
  advance level = level + delta;
}
own fn stopStrip(walk) returns array { cancel; }
```

The compiler supplies the `opening` and `progress` alternatives. Only their primitives can construct them. They must be matched before the caller can use the payload. The table gives primitive costs before dispatch, matches, focus or wrapping. Here `e` is the checked cost of the edit expression.

| Operation and result | Grant | Work | Change in held credits | Change in live cells |
| --- | ---: | ---: | ---: | ---: |
| `start` succeeds with `ready(walk)` | 2 | 1 | +1 | +1 |
| `start` returns `refused(array)` unchanged | 2 | 1 | 0 | 0 |
| `advance` returns `yielded(walk)` | 4 + e | 4 + e | 0 | 0 |
| `advance` at the end returns `done(array)` | 1 | 2 | −1 | −1 |
| `cancel` returns the current array | 0 | 1 | −1 | −1 |

Refusal returns one liquid credit. An advance tests the position, loads the word, evaluates the expression, stores the result and increments the position. Even the last edit yields. One further advance observes the end. Cancellation needs no spare storage or liquid credit at the primitive level. Calling a cleanup function and reaching its cancellation instruction still needs a grant.

[Walk.advance_spec](../V/Walk.lean) proves that each edit decreases the remaining length by one. For a fixed edit, `Walk.prefix_spec` proves that cancelling after any number of edits returns exactly the mapped prefix and untouched suffix with capacity preserved. `Walk.complete` proves that a length-`n` buffer finishes after `n+1` advances, given a successful start. [Compiled steps](../V/LinearWalk.lean) reuse ordinary V word expressions. Edits may change between calls. Only the buffer, position and credit persist.

The [lighting library](../examples/library/lights.vlib) packages two strips in one opaque value. Each can finish while its sibling remains paused. Its `powerOff` contract proves that eight liquid steps, two frames and zero extra cells suffice. The [trace](../examples/library/lights.out) shows nine steps spent with one still-active strip. Its held credit pays for the ninth step. [Tests](../tests/walk.py) check cancellation at every prefix for lengths zero through six and sixteen, as well as refusal, completion, wraparound and invalid resolution.

## What does the caller have to supply?

The checker prints the following inferred bounds. For the single buffers below, `c` is incoming capacity, including spare slots and excluding the header. A grant counts liquid credits supplied by the caller. Additional cells include temporary storage during copying.

| Library call | Grant at most | Additional cells at most | Frames |
| --- | ---: | ---: | ---: |
| `begin(array, n)` | c + n + 6 | max(2c, c + n) | 1 |
| `acquireThree(array)` | c + 10 | max(2c, c + 3) | 2 |
| `commit(Ticket, x)` | 2 | 0 | 1 |
| `abort(Ticket)` | 2 | 0 | 1 |

Each dispatched call costs one step and occupies one frame. Each match or wrap costs one step. Tags and immutable word arguments occupy no separately metered cells. A successful reservation holds `n+1` credits for the primitive fill or cancellation. The call and match that reach that primitive still require liquid steps. On a ticket for three words, `abort` draws two liquid steps, spends three steps in total and returns three. The private balance falls from four to zero.

[Compiled bodies](../V/Linear.lean) carry proofs that every returned receipt follows a permitted path and fits its bounds. Pool preflight specializes the flow with the incoming owner's tags and the concrete word arguments. For instance, `record` needs one frame on refusal and two when ready. The pool checks the liquid grant at each prefix, reusing refunds. A shortage of cells can select refusal. The [pool transfer](../V/LinearTransfer.lean) proves that the result replaces only the extracted owner and that simultaneous storage equals entry occupancy plus the receipt's peak. The [ledger](Resources.md) tracks all unspent private credits.

## How control flow changes a price

The [flow analysis](../V/LinearFlow.lean) pairs each resource estimate with a transformation of a partial tree of [constructor tags](../V/LinearPath.lean). A match removes a tag and a wrap adds one. A product carries both subtrees. Selecting one side leaves the sibling's observations intact, including nested tags. A permutation moves the observations with the owners. When known tags disagree, the compiler rules out the composition. [Product tests](../tests/focus.py) cover a nested match after reordering and an input pair that needs only one frame on the fast path. See [resource flow through sums and products](ResourceFlow.md) for the proof boundaries and limits.

A caller can request the overall price with `v check`. The same report shows `from` rows for public input tags and `on` rows for public result tags. Private cases stay hidden. For example, the two exits of `begin(array, n)` at capacity `c` have these bounds.

| Exit | Grant | Net debit | Peak extra cells | Retained growth | Frames |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ready | c + n + 6 | c + n + 6 | max(2c, c + n) | c + n | 1 |
| Refused | max(c + n + 3, 5) | 5 | 0 | 0 | 1 |

Net debit bounds the grant minus the refund. It includes newly held credits. For instance, a refused request at capacity one and count four may require eight credits to enter. After wrapping the refusal, at most five of those credits remain spent. A continuation can use the difference. Neither a peak nor a grant says how much is still tied up at return.

For consecutive operations `f` and `g`, evaluate `g` at the incoming capacity plus the growth bound of `f`. Then apply the same [composition rule](../V/LinearEffect.lean) to each compatible pair of paths.

```text
grant  = max(f.grant, f.debit  + g.grant)
debit  =     f.debit  + g.debit
peak   = max(f.peak,  f.growth + g.peak)
growth =     f.growth + g.growth
frames = max(f.frames, g.frames)
```

Each call adds a dispatch step and one frame around the body. The [bound representation](../V/LinearUpper.lean) keeps maxima of quadratic time bounds and affine storage bounds and discards terms dominated at all nonnegative inputs. A sequence or branch that produces more than 16 paths or more than 16 terms for a single path's grant or peak falls back to one conservative bound. This implementation choice controls analysis cost and can lose correlations. The proof covers that fallback too.

Paths also track whether a word is zero or positive and whether a reservation fits or is refused. When the room available to the owner stays the same, the checker can combine the reservation facts across calls. Substituting known words or identifying equal parameters can make two facts incompatible and remove a path. Focusing on one component keeps word tests and discards its room tests because different components can have different spare capacity. Each composed fact list retains up to 16 entries. Dropping facts can make a bound looser. [Path facts](../V/LinearFacts.lean)

### Checkpoints

A [client](../examples/library/paired-booking.v) gets two arrays back from a library. On `Ready` the library promises enough spare capacity on each array for its respective write. Here is the successful arm.

```v
Ready {
  second { reserve offsets; match { ready { fill 0; } refused {} } }
  checkpoint spare first >= records;
  first { reserve records; match { ready { fill 7; } refused {} } }
}
```

Each reservation can generate four alternatives. Combining both writes before considering the outer refusal can produce 17 paths and lose the information needed for the proof. At the checkpoint V first composes the preparation and the index write. The published guarantees rule out growth and refusal on the successful arm. V can then price the record write using the spare space it still knows about.

- Use `checkpoint;` to choose where V finishes the preceding part of the proof. Add one lower bound, as above, to check exactly what survived. Try changing `records` to `offsets` and read the error at the checkpoint. The two amounts are independent.
- An opaque owner also works. In the `Booked` arm, before opening the bundle, try `checkpoint measure data >= records;`. Use a literal or an in-scope word on the right. Projections from `input` belong in the function contract.
- The checker uses the [same rule](../V/LinearMeasure.lean) as for an exported lower bound. The claim adds no assumptions and publishes nothing to clients. A bare checkpoint and a checked checkpoint at the same location give the same price when the claim succeeds.
- A checkpoint can occur inside `match` or `if`. The [elaborator](../V/LinearStages.lean) uses a private sum to remember which arm continues. It charges the source test once. A checkpoint adds no V steps, storage cells or frames. Local word bindings, focused blocks, scratch scopes and word-returning loans finish enclosed stages locally. Place a checkpoint **between** focused blocks to reason about both owners.
- Placement matters. A checkpoint cannot recover information already discarded or a guarantee omitted by a contract. It can also prevent two adjacent focuses from using a tighter joint price. Use one where an intermediate fact matters.

### Ownership proof clauses

An `own fn` can put a `prove` block between its result type and body. A `when` guard equates one word parameter to a word literal (`when width == 0`) or to another word parameter (`when fallback == width`). An unguarded clause applies to every input. The linker checks each explicit cap independently for all matching inputs, including when nobody calls the function. The function still accepts all its ordinary inputs, and the clauses add no runtime assertions.

A separate [progress clause](Modularity.md#publishing-progress) states how many free cells suffice to return a result with the other resources funded. Use `progress with 0 free_cells;` to cover even a full pool. A fallible allocator can meet this promise by returning a charged refusal. The clause is unconditional and accepts the same affine expressions as cell bounds. A `call contract` uses the declared allowance when present.

For example, `prove { when count == 0 infer; }` publishes the inferred price for the zero case. The [padding function](../examples/library/padding.v) needs three frames in general because its refusal arm can call a marker helper. Zero always fits, so the specialized price needs two frames. Pool preflight uses the known count and tags even when the function has no `prove` block. [Padding trace](../examples/library/padding.out)

Proof clauses can bound `grant`, `extra_cells`, `frames`, `net_debit` and `growth`, including dispatch. Both time caps accept products of two affine expressions. Both storage caps stay affine. Affine expressions use natural literals, entry `capacity`, word parameters, addition and scaling by literals. A frame cap is a natural literal. After substituting the guard, the checker requires the cap's coefficients to dominate those of each inferred term. This conservative comparison can reject a valid cap. [Cap checker](../V/LinearHint.lean)

The [contract rules](Modularity.md#what-remains-available-after-a-call) explain how to publish guaranteed returns and limits on retained storage to a client that cannot depend on the provider's internal paths. The same [certificate](../V/LinearHint.lean) checks the general case, a guarded input case or the flow restricted to a named exit.

The [routing client](../examples/library/ticket-routing.v) uses one equality for every possible request size.

```text
own fn routeAndWrite(array, word width, word fallback, word value) returns array
prove { when fallback == width grant <= capacity + fallback + 18; } {
  call route(width);
  call forward();
  call write(fallback, value);
}
```

A refused request leaves the owner unchanged. An equal retry must also fail. At capacity zero and widths five and five, the general grant bound is 26, the declared ceiling is 23 and the inferred bound for this case is 20. The [call](../examples/library/ticket-routing.out) needs 20 credits, spends 18 and returns two. Removing the equality makes the ceiling invalid. For example, capacity one and widths five and two need 24 credits and the ceiling would allow only 21.

### Retry experiment

The [retry client](../examples/library/tickets-retry.v) needs a second reservation only if the first one leaves the array unchanged. Its old price allowed growth on both requests and charged both full grants. The new price uses the refusal's zero growth and five-step net debit for the retry. Let `w` be the requested width.

| Measure | Previous bound | Flow bound | At c = 1, w = 4 |
| --- | --- | --- | --- |
| Grant | 4c + 2w + 18 | max(c + 17, c + w + 10) | 30 → 18 |
| Peak extra cells | 8c + 3w + 1 | max(2c, c + w, c + 1) | 21 → 5 |

For width zero, the initial reservation always fits. For width one, the first refusal leaves the same room for another one-word request, which must also be refused. The retry client checks explicit caps for both cases and a grant and frame cap for all inputs. The [example trace](../examples/library/tickets-retry.out) shows a 10-credit zero call and a 13-credit one-word call with ballast occupying the spare cell. The five-cell peak in the table requires enough room for the full request. The maxima can come from different paths.

The [regression sweep](../Workloads/Flow.lean) varies starting capacity from zero through six, width from zero through ten, initialized length from zero through capacity, and spare space from zero through one above the largest possible request. It checks 3,711 concrete executions and compares each price with the largest observed use for each of the 77 capacity and width pairs. The general bound is tight for 48 grants and 70 peaks. Specializing width zero and one makes the grant tight for 62 pairs and the peak tight for all 77. Pricing with concrete widths also reaches those counts. The safety proof applies to every input.

All 15 remaining loose grants in the sweep occur at `2 ≤ w ≤ c`. A copy for either request would need exactly `2c` spare cells. If the first request fails, the marker can still fit in an existing slot, but it cannot trigger a successful copy. The current analysis charges for that copy. A useful next hint would relate the requested width to capacity and distinguish in-place success from growth.

## Settlement and the next request

The [settlement library](../examples/library/exchange.vlib) accepts two `Attempt` values from the [ticket library](../examples/library/tickets.vlib). It commits both if both succeeded, otherwise it aborts whichever succeeded. It cannot inspect the private representation of `Ticket`. Its public clause verifies a grant of at most nine steps, zero extra cells and two frames.

The [funded example](../examples/library/settlement.v) acquires two tickets for 33 words each. The caller supplies exactly nine fresh credits to `settle` and delays the final two drop credits until afterward. Each input carries 34 credits. The [trace](../examples/library/settlement.out) spends 77 inside the call and returns no obligations. The [regression](../tests/settlement.py) withholds one fresh credit and checks that both check and trace reject dispatch.

The more discriminating test starts with two single-word arrays and an eight-cell pool. The first reservation of two additional words grows its allocation from one to three. The second cannot fit the replacement alongside the old allocation. Cancellation preserves that first allocation.

| Observation after settlement | [A acquired first](../examples/library/settlement-a.out) | [B acquired first](../examples/library/settlement-b.out) |
| --- | --- | --- |
| Initialized data | A = [9], B = [2] | A = [9], B = [2] |
| Free steps, held steps | 76, 0 | 76, 0 |
| Occupied cells | 6 | 6 |
| Capacities of A and B | 3, 1 | 1, 3 |
| Retry on A for two words | Succeeds in place | Refused |

In the second run two pool cells are free, but a replacement for A needs three cells at once. Dropping B before retrying makes both orders succeed. This control separates the location of spare capacity from the total number of occupied cells.

The [Lean results](../V/OwnerObservations.lean) characterize successful reservation by the available room of that particular buffer. They also prove a stronger postcondition for cancellation. If a reservation of `n` succeeds, cancel preserves the data and leaves at least `n` spare slots on the returned buffer. Every subsequent request of size `m ≤ n` on that unchanged buffer succeeds with no growth, zero extra cells and a primitive grant of `2 + m`, even with no unallocated cells. Wrapper and dispatch costs are separate.

### Spare capacity on a public exit

The [new settlement library](../examples/library/spare-retry.vlib) exposes which array kept the allocation. It publishes the following clauses on both acquisition orders.

```v
prove {
  on Kept spare first >= 3;
  on Other spare second >= 3;
}
```

On `Kept` the first returned array has at least three uninitialized slots inside its current allocation. On `Other` the second one does. Neither claim spends any of the pool's remaining storage. Both success and failure of the two reservations together have separate public cases without a spare guarantee.

The [client](../examples/library/spare-retry.v) starts with five cells. Two headers and the winning allocation occupy all five. It matches the exit and retries on the specified owner. With A first, A receives three copies of 8. With B first, B does. Both calls leave the other buffer empty. The provider reverses acquisition by permuting the inputs, calling the same operation and mapping the exits and owners back to the original order.

For an array result use `spare >= 3;`. For a plain pair use `spare first >= 3;`. For nested products follow the public payload, as in `on Retained spare first.second >= 3;`. A positive claim must hold on every compatible path. Merging two paths with three and four spare slots permits a claim of three. Forgetting which array kept the allocation loses both positive guarantees. The checker rejects private exits and paths that do not end at an array.

The [proof](../V/LinearSpare.lean) applies to receipts covered by the function's flow. Once a buffer has been selected on that exit, any primitive reservation up to the stated size succeeds with no copying or growth and a grant of two plus the request size. The [flow rules](ResourceFlow.md#spare-capacity-and-retention) explain how the facts move and when they are discarded.

A claim belongs to the function returning a value. Other producers of the same public exit type need not promise the same capacity. A helper accepting an arbitrary value of that type therefore cannot assume the claim. Pool admission can inspect the actual live owner.

An [ordinary linked call](../V/LinearExport.lean) sees at most the declared minima when any spare or measure clauses are present. Other positions get zero. Without these clauses it retains inferred flow. Dispatch costs, exit paths and other prices still come from the linked code. A [contract call](Modularity.md) limits **all** those facts to the declared interface, even when no spare clause is present.

The [boundary regression](../tests/spare.py) reserves three slots and cancels. On the successful exit a client tries the same request with a costly fallback. Publishing three allows the checker to rule out the fallback and certify the whole call at `capacity + 16` credits. Publishing only two makes that proof fail even though the implementation has not changed. Publishing four fails at the provider.

### Named measures on opaque owners

A ticket can carry a promise about a later operation. In the [booking library](../examples/library/booking.vlib), the library author gives its reserved slot count a public name. The definition stays inside the private type.

```v
linear Ticket {
  Run(pending);
  measure width = reserved;
}
exits Attempt { Ready(Ticket); Refused(array); }
```

`v check` prints the name `width` on the opaque type. Only the defining module can construct or match `Run`. A measure is a logical observation for checking contracts. There is no extra stored word, runtime getter or associated charge.

The two functions make different promises.

| Operation | Published clause | Meaning |
| --- | --- | --- |
| `order(array, word width)` | `on Ready measure width >= width;` | The returned ticket covers at least the requested number of slots. The right side names the word argument. |
| `releaseTicket(Ticket)` | `spare >= input.width;` | The returned array has at least the incoming ticket's width available in place. |

The [adapter](../examples/library/prepare.vlib) proves a fact about the result of both calls. It exports `Room` and `prepare`, so its [client](../examples/library/booking.v) needs no ticket type.

```v
own fn prepare(array, word width) returns Room
prove {
  grant <= capacity + width + 11, extra_cells <= 2*capacity + width, frames <= 2;
  on Reserved spare >= width;
} {
  call contract order(width);
  match {
    Ready { call contract releaseTicket(); wrap Room.Reserved; }
    Refused { wrap Room.Full; }
  }
}
```

A subsequent `call contract prepare(width)` can fund an immediate retry on `Reserved` without a second growth allowance. The [trace](../examples/library/booking.out) also exercises a fresh order that cannot grow. It charges ten steps and returns the original contents.

[A second provider](../tests/modules/provider.vlib) cancels at acquisition and interprets `width` as the array's spare capacity. Both implementations publish `amortized steps <= 3*width + 6, slots <= width;` for acquisition and two steps with zero additional slots for release. The [opaque comparison](Modularity.md#choosing-a-boundary-when-a-representation-changes) checks both operations. A pending ticket can hold cleanup credits that the second provider has already returned. Keep live tickets within their issuing library.

**Declaring a measure.** Put declarations after the single constructor of an opaque `linear` type. Use `reserved` for the count of a `pending` reservation or `spare` for uninitialized slots in an array. You can also forward a public measure from an earlier opaque type. Follow the source with a product path such as `second.first` when selecting a component. Each name and resolved leaf must be unique within that type. Multi-constructor types would need a definition for each alternative. V currently rejects them and measures on public `exits` types.

[Paired booking](../examples/library/paired-booking.vlib) wraps two imported tickets. Clients can pass a whole `Bundle` to `openPair`. They cannot build a bundle using tickets from different orders or destructure it to exchange them.

```v
linear Bundle {
  Pair(Ticket, Ticket);
  measure data = width first;
  measure index = width second;
}
```

Each `width` refers to the selected ticket's published measure. The wrapper needs no knowledge of how a ticket stores it. A further wrapper around `Bundle` can forward both names from that same child. Each reaches a different leaf. [Tests](../tests/paired_booking.py) exercise both representations and reject duplicate projections, private field access and crossed guarantees. The association lasts while the tickets are sealed. Once an operation releases plain arrays, clients can freely recombine them.

**Writing a bound.** Use `measure name` or `spare` with an optional output path. On an exit the path starts at that exit's payload. The right side accepts a word, a literal or an input projection such as `input.first.width` or `input.second.spare`. The amount transferred from an input is capped at the largest word, the largest request V can express. A bound can preserve a quantity through a helper, as in `measure width >= input.width;`. The checker treats unrelated word arguments and sibling fields independently.

The [prepared log](../examples/library/allowance.vlib) defines `measure allowance = spare second;` on a private pair of arrays. Opening the log reverses the pair and promises `spare first >= input.allowance;`. The [caller](../examples/library/allowance.v) appends two markers to the log without changing the source IDs. Publishing the same guarantee on the other output fails.

The [regression](../tests/measures.py) also reproduces the motivating LAS counterexample. With only numeric budgets, two implementations can reserve the requested width or zero, satisfy the same contract and later return `[9, 8]` or `[9]`. Publishing the width rejects the zero-reservation provider. Omitting either guarantee prevents the client proof across both contract calls. All four combinations of linked and contract calls pass with the two guarantees.

### A guarantee that follows a parameter

The [capture library](../examples/library/variable-retry.vlib) takes a reference array and a sample array. It reserves the requested space on the second owner, aborts the opaque ticket and returns the sample array first. [Trial 07](../trials/07-intake/protocol.sha256) seals this provider byte for byte, including its positional projections.

```v
own fn prepareCapture(array, array, word width) returns CaptureSpace
prove {
  grant <= capacity + width + 14, extra_cells <= 2*capacity + width, frames <= 2;
  on Ready spare first >= width;
} {
  second { call begin(width); }
  match second {
    Ready {
      second { call abort(); }
      reorder (reference, samples) to (samples, reference);
      wrap CaptureSpace.Ready;
    }
    Refused {
      reorder (reference, samples) to (samples, reference);
      wrap CaptureSpace.Full;
    }
  }
}
```

On `Ready`, [the caller](../examples/library/variable-retry.v) can reserve `width` on the first array again and fill the missing samples. The checker keeps the same peak bound for the whole operation as for preparation alone. Changing the retry to use the other array loses that proof. Width zero also works. The example tries widths zero, three and one. The last request fails without disturbing the earlier samples.

The [provider swap](../tests/variable_spare.py) checks this client with both opaque tickets and direct reservation. The same client verifies its grant and cell clauses with each provider. The direct version uses one fewer frame. Both implementations are linked and checked separately. This test does not prove arbitrary provider substitution.

A claim can name a literal or one word parameter. The checker compares symbolic identities and constants and understands the endpoints of the word range. It does not solve general inequalities between different parameters. Local aliases retain their exact value for these comparisons. A computed local may have distinct lower and upper bounds. See [how a bound crosses a call](ResourceFlow.md#how-a-bound-crosses-a-call).

## What the clients show

In the [two-ticket trace](../examples/tickets.out), the two original arrays and pushes cost six steps. Both requests succeed. The older request finishes first, and the newer one is cancelled.

| Pool call | Liquid grant | Work | Held across both owners afterwards | Refund |
| --- | ---: | ---: | ---: | ---: |
| `begin(a, 2)` | 9 | 6 | 3 | 0 |
| `acquireThree(b)` | 11 | 7 | 7 | 0 |
| `record(older, 5)` | 4 | 7 | 4 | 0 |
| `rollback(newer)` | 4 | 5 | 0 | 3 |

Four reads and two drops bring total work to 37 steps. Peak occupancy is ten cells and two frames. The final arrays are `[9, 5, 5]` and `[2]`. Cancellation preserves the second array's enlarged capacity of four.

The retry client matches `Attempt` outside the library. It asks for a run, then tries to write a single zero marker on refusal. With one spare cell the zero-width call leaves `[9]`, and the one-word and four-word runs both refuse their initial request and their retry. Dropping the ballast makes two cells available. The next four-word run refuses its initial request, then writes the marker to produce `[9, 0]`. An empty destination with three spare cells takes the direct path and produces `[7, 7, 7]`. The public tag is enough to express the policy. The unchanged-on-refusal guarantee comes from the library implementation and its primitive semantics.

The [routing client](../examples/library/ticket-routing.v) reverses the declaration order and renames both exits. It forwards the result unchanged to another handler. At capacity one with width five and fallback width two, the combined function infers a grant of 24. The [observed fallback](../examples/library/ticket-routing.out) uses all 24. A separate regression routes a nested three-way sum without any reservation. The local route needs two frames. The remote route would need three, but its input tag is unreachable from the local entry point.

[Source-level tests](../Workloads/Linear.lean) compare the linked library against the original Lean actions over five input capacities, seven space allowances, two acquisition forms and two closing operations. They check contents, grants, credits, overlap, frames and the extra cost of a forwarding call. Negative cases cover private construction and matching, invalid joins, stale handles, double resolution, unfunded calls and stranded obligations.

Two further regressions isolate the accounting rules.

- A local ticket implementation reserves two words, immediately cancels and drops the array. The complete run spends nine steps. With nine supplied, cancellation has only one free step and requires two. With ten supplied, the refund arrives after the match and the program ends with one step left.
- Forty nested types each offer two cases carrying the previous type. The checker shares their declarations and follows the active payload when measuring it. The client wraps and unwraps a single array in 84 steps including allocation, calls and disposal. Expanding every possible tag sequence would visit more than a trillion leaves.

## The original Lean model


An [action](../V/Owned.lean) transforms its entire input ownership context into its output context. A product represents simultaneous owners. A sum represents alternative exits. The sequential composition rule requires the entire output type to match the next input type. `first` and `second` lift an action over an untouched owner. They preserve its contents and keep its private credits unavailable to the other action. `branch` requires a continuation for each alternative.

| Operation | Input | Output | Resource promise |
| --- | --- | --- | --- |
| `reserve n` | Buffer | Pending or original buffer | On success the reservation holds `n+1` credits. On refusal the original owner is returned and two credits are spent. |
| `acquire n` | Buffer | Same alternatives | A separate call adds one dispatch step and one frame. |
| `finish x` | Pending | Buffer | Append `n` copies of `x`. Spend all `n+1` held credits. |
| `cancel` | Pending | Buffer | Preserve the initialized prefix and acquired capacity. Spend one credit and return `n`. |
| `resolve x` or `release` | Pending or original buffer | Buffer | Finish or cancel the successful case. Pass the refused owner through unchanged. |

The capacity policy is a library choice. If the spare slots suffice, the library keeps the existing allocation. Otherwise it requests the larger of twice the original capacity and the length plus `n`. The old allocation stays live during the copy. On success it charges one setup step and one per copied word. On refusal it copies nothing. Cancellation restores the original contents and retains any new capacity. A client requiring the old capacity on cancellation would need a different contract.

Each receipt proves the following credit equation and an upper bound on live storage. The grant is the amount needed before the action. Returned credits become available to the next action.

```text
held(input) + need = held(output) + work + give
need(f then g) = need(f) + max(0, need(g) - give(f))
```

`Action.settle` accepts only closed input and output types with zero held credits. It checks the grant and frame limit. Space is supplied separately, so a shortage can select the refusal path. The negative tests reject resolving a reservation twice, treating a transferred buffer as available again, and settling a program that might still own a reservation.

### Two live reservations in the model

The [Lean client](../Workloads/Ownership.lean) uses the primitives directly, omitting source-level tag operations, pool setup, reads and drops. Start with `[9]` and `[2]`, each at capacity one. Reserve two and three new words respectively. The two separate calls use one reusable frame. At the second resize, two additional slots from the first growth remain live and four new slots are acquired. Peak additional storage is six cells.

| Step | Work | Credits held afterwards | Credits returned |
| --- | ---: | ---: | ---: |
| First acquisition | 3 | 3 | 0 |
| Second acquisition | 3 | 7 | 0 |
| Finish the first with 5 | 3 | 4 | 0 |
| Cancel the second | 1 | 0 | 3 |

A grant of 13 is sufficient. A grant of 12 fails even though final work is ten. The owners return as `[9,5,5]` at capacity three and `[2]` at capacity four. With five spare cells, the second request is refused and the first can still finish. The second buffer then has its original capacity one. The client also compares separate and inline acquisition over four capacities and six storage allowances.

## Connection to the existing compiler

[OwnerBridge.lean](../V/OwnerBridge.lean) uses the action library as an independent interpretation of this declaration.

```text
fn append(mut array b, word x) steps infer {
  try reserve b else return;
  push b x;
  return;
}
```

`compile_append` proves that the corresponding `ArrayFn` syntax tree compiles, and that the returned implementation agrees with the library for every buffer, word and amount of spare storage. Observations include refusal, all initialized words, final capacity, work, peak additional storage and nested frame depth. The explicit `return;` pays the final step. The two-stage model assigns that step to closing the reservation. The proof compares spending rather than the size of the grant. An up-front estimate can legitimately leave slack.

`forward_equivalent` proves that removing the forwarding dispatch around any fixed fallible callee preserves its result, owner and scratch, saving one step and one frame. It assumes the same callee on each side. General equivalence of independently recompiled callees remains open.

## Limits of the evidence

V supports structural products, nominal alternatives and a suspended single-buffer walk. A walk saves a position at an element boundary. General continuations and direct access to private fields remain open. Owned functions can borrow concrete and contracted streams under the restrictions above. Their inferred time bounds must fit the quadratic ownership model. A report loan currently requires exactly two readers. A block can compute local counts, borrow a scalar and allocate scoped scratch arrays. An opaque owner can retain word cells across calls. Each cell must be consumed to read it. A library defines the policy for refusal and cancellation. In particular, it must decide whether completed edits or enlarged allocations should remain visible.

The proofs cover compiled resource receipts and admitted pool transitions. Parsing, file visibility and the connection between source intent and compiled behavior rely on the checker and tests. The model excludes host memory, physical timing and scheduler progress. The printed bounds describe resource use, with no source-level clause yet for specifying or proving that a particular exit preserves every input word.

The recording experiment used known providers and a client developed alongside the checker. A future blind trial should freeze a public contract and try an unseen retry client against two implementations. An unchanged refusal permits a safe retry. A partial write would require an explicit progress value or rollback. Compare the caller's decisions against the facts available in the published interface, and measure how much the remaining arithmetic uncertainty affects the storage bound.
