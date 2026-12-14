import TestSuite.Support

namespace TestSuite.Streams
open V

private def streamCollector : String := "
  fn collect(mut array dst, array src, word seed) returns word steps infer {
    let start = seed + 1;
    state acc {
      sum = start;
      bias = acc.sum - seed;
    }
    for sample in src {
      set acc.sum = acc.sum + sample;
      emit dst sample + acc.bias;
    }
    return acc.sum;
  }
"

private def testStreamIsolation : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 200 20 0 2 (streamCollector ++ "
    draw 200;
    array src;
    push src 5;
    push src 0;
    array dst;
    call collect(dst, src, 2);
    call collect(dst, src, 7);
    read src 0;
    read src 1;
    read dst 0;
    read dst 1;
    read dst 2;
    read dst 3;
    drop dst;
    drop src;
  "))
  let trace ← fromExcept (Pool.trace entries pool)
  requireCheck "streaming calls initialize private state from each call's seed"
    (trace.any (fun row => row.contains "collect(dst, src, 2)" && row.contains "result=8") &&
      trace.any (fun row => row.contains "collect(dst, src, 7)" && row.contains "result=13"))
  let reads := trace.filter (·.startsWith "read dst ")
  let [first, second, third, fourth] := reads
    | throw (IO.userError "expected four emitted words")
  requireCheck "each call appends one copy using its own initialized record fields"
    (first.startsWith "read dst 0 -> 6 " && second.startsWith "read dst 1 -> 1 " &&
      third.startsWith "read dst 2 -> 6 " && fourth.startsWith "read dst 3 -> 1 ")
  requireCheck "streaming reads preserve all source words"
    (trace.any (·.startsWith "read src 0 -> 5 length=2") &&
      trace.any (·.startsWith "read src 1 -> 0 length=2"))
  for (label, body) in [
    ("a stream destination cannot alias its input", "array a; call collect(a, a, 0); drop a;"),
    ("a stream call cannot omit its input", "array a; call collect(a, 0); drop a;"),
    ("a stream call cannot pass extra inputs",
      "array a; array b; array c; call collect(a, b, c, 0); drop c; drop b; drop a;"),
    ("a stream input must be an array", "array a; queue q; call collect(a, q, 0); drop q; drop a;"),
    ("a stream input needs a live handle", "array a; call collect(a, missing, 0); drop a;")
  ] do
    expectPoolError label (poolSource 100 12 0 2 (streamCollector ++ "draw 100; " ++ body))
  for (label, body) in [
    ("stream input words are read-only", "for sample in src { set sample = 0; emit dst sample; }"),
    ("emit must target the mutable destination", "for sample in src { emit src sample; }")
  ] do
    expectPoolError label (poolSource 0 0 0 0 (
      "fn bad(mut array dst, array src) steps infer {" ++ body ++ "}"))

private def testStreamBatchGrowth : IO Unit := do
  let (_, .pool pool) ← Library.load "trials/01-bisect/attempt/batch.v"
    | throw (IO.userError "expected the batch trial pool")
  let dst : Buffer := ⟨#[⟨1, by decide⟩, ⟨3, by decide⟩], 2, by decide⟩
  let incoming : Buffer := ⟨#[⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], 4, by decide⟩
  for inlineCalls in [false, true] do
    let table ← fromExcept (Borrow.linkWith inlineCalls pool)
    let ⟨fn, args⟩ ← fromExcept
      (Borrow.resolveStream table "insert_batch" "sorted" ["incoming"] [])
    let dispatch := if inlineCalls then 0 else 1
    requireCheck "batch bound uses the sum of the two entry lengths"
      (fn.bound.eval 5 == 5 * (43 * 5 + 7 + 2 + dispatch) + 5 + 2)

    let declined := fn.run dst [incoming] args 4
    requireCheck "insufficient space for the final resize leaves the destination untouched"
      (declined.result.isFull && declined.after.data == dst.data &&
        declined.after.capacity == dst.capacity && declined.scratch == 0 && declined.work == 2)

    let grown := fn.run dst [incoming] args 5
    requireCheck "retry on the exact cell limit reserves once and inserts the whole input"
      (!grown.result.isFull && grown.after.data.toList.map Fin.val == [0, 1, 1, 3, 3] &&
        grown.after.capacity == 5 && grown.scratch == dst.capacity)

    let presized : Buffer := ⟨dst.data, 5, by decide⟩
    let mut expected := presized
    let mut expectedWork := 2
    for word in [3, 0, 1] do
      let ⟨helper, helperArgs⟩ ← fromExcept (Borrow.resolve table "insort_right" [word])
      let step := helper.code.run expected helperArgs 0
      expected := step.after
      expectedWork := expectedWork + 2 + dispatch + step.work
    let reused := fn.run presized [incoming] args 0
    requireCheck "batch meters setup, each argument and dispatch, and actual child work"
      (!reused.result.isFull && reused.after.data == expected.data &&
        reused.after.capacity == 5 && reused.scratch == 0 && reused.work == expectedWork &&
        grown.work == expectedWork + dst.data.size)

private def cursorMerge (budget : String) : String :=
  "fn merge(mut array dst, array left, array right) steps " ++ budget ++ " {
    for x in left, y in right prefer x <= y as item { emit dst item; }
  }"

private def testCursorMerge : IO Unit := do
  let (_, pool) ← preparePool (poolSource 0 0 0 0 (cursorMerge "infer"))
  let seeded : Buffer := ⟨#[⟨9, by decide⟩], 1, by decide⟩
  let left : Buffer := ⟨#[⟨1, by decide⟩, ⟨3, by decide⟩], 2, by decide⟩
  let right : Buffer := ⟨#[⟨2, by decide⟩], 1, by decide⟩
  for inlineCalls in [false, true] do
    let table ← fromExcept (Borrow.linkWith inlineCalls pool)
    let ⟨fn, args⟩ ← fromExcept (Borrow.resolveStream table "merge" "dst" ["left", "right"] [])
    let words := fun buf : Buffer => buf.data.toList.map Fin.val
    let empty := fn.run seeded [Buffer.empty, Buffer.empty] args 0
    let onlyLeft := fn.run Buffer.empty [left, Buffer.empty] args 2
    let onlyRight := fn.run Buffer.empty [Buffer.empty, right] args 1
    requireCheck "empty cursor loops preserve the destination and drain either input alone"
      (!empty.result.isFull && empty.after.data == seeded.data && empty.after.capacity == 1 &&
        empty.work == 2 && !onlyLeft.result.isFull && words onlyLeft.after == [1, 3] &&
        onlyLeft.after.capacity == 2 && onlyLeft.work == 8 &&
        !onlyRight.result.isFull && words onlyRight.after == [2] && onlyRight.work == 5)
    let refused := fn.run seeded [left, right] args 3
    requireCheck "a refused exact resize leaves old words and capacity intact"
      (refused.result.isFull && refused.after.data == seeded.data && refused.after.capacity == 1 &&
        refused.scratch == 0 && refused.work == 2)
    let grown := fn.run seeded [left, right] args 4
    requireCheck "a successful exact resize appends the merge after the original words"
      (!grown.result.isFull && words grown.after == [9, 1, 2, 3] &&
        grown.after.capacity == 4 && grown.scratch == 1 && grown.work == 18)
    let reserved : Buffer := ⟨seeded.data, 4, by decide⟩
    let reused := fn.run reserved [left, right] args 0
    requireCheck "existing capacity avoids copying and needs no temporary cells"
      (!reused.result.isFull && reused.after.data == grown.after.data && reused.after.capacity == 4 &&
        reused.scratch == 0 && reused.work == 17)
    let priced ← fromExcept (ArrayPricing.infer pool "merge" inlineCalls)
    let growQuote ← fromExcept (priced.quote 1 1 [2, 1])
    let reuseQuote ← fromExcept (priced.quote 1 4 [2, 1])
    let drainQuote ← fromExcept (priced.quote 0 0 [0, 2])
    let emptyQuote ← fromExcept (priced.quote 1 1 [0, 0])
    requireCheck "concrete cursor quotes account for comparison count and copy work"
      (growQuote == 18 && reuseQuote == 17 && drainQuote == 8 && emptyQuote == 2 &&
        priced.bound.eval 4 == 26)
  let (entries, pool) ← preparePool (poolSource 100 11 0 1 (cursorMerge "infer" ++ "
    draw 100;
    array dst;
    push dst 9;
    array left;
    push left 1;
    push left 3;
    array right;
    push right 2;
    array staging;
    call merge(dst, left, right) else {
      drop staging;
      call merge(dst, left, right);
    };
    drop dst;
    drop left;
    drop right;
  "))
  let trace ← fromExcept (Pool.trace entries pool)
  let calls := trace.filter (·.startsWith "call merge(dst, left, right)")
  let [refused, retried] := calls
    | throw (IO.userError "expected a refusal followed by one retry")
  requireCheck "cursor fallback can release space and retry with the original destination"
    (refused.contains "full reserved=18 spent=2 returned=16 length=1 capacity=1 words=[9]" &&
      retried.contains "ok reserved=18 spent=18 returned=0 length=4 capacity=4 words=[9, 1, 2, 3]")

private def testCursorLocals : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 250 25 0 1 "
    fn alternate(mut array dst, array left, array right, word phase) returns word steps infer {
      state acc {
        phase = phase;
        last = 0;
      }
      for x in left, y in right prefer select(acc.phase, x < y, x > y) as item {
        set acc.phase = 1 - acc.phase;
        set acc.last = item;
        emit dst item;
        if item == 2 { emit dst 10 + item; }
      }
      return acc.last;
    }
    draw 250;
    array left;
    push left 5;
    push left 9;
    array right;
    push right 1;
    push right 2;
    array dst;
    call alternate(dst, left, right, 0);
    drop dst;
    drop left;
    drop right;
  ")
  let trace ← fromExcept (Pool.trace entries pool)
  requireCheck "cursor predicates read current locals and conditional emits reserve their maximum"
    (trace.any (fun row => row.contains "alternate(dst, left, right, 0) -> ok result=2" &&
      row.contains "length=5 capacity=8 words=[5, 1, 9, 2, 12]"))

private def testCursorValidation : IO Unit := do
  for (label, body) in [
    ("duplicate heads", "for x in left, x in right prefer x as item {}"),
    ("duplicate item", "for x in left, y in right prefer x as y {}"),
    ("parameter shadow by a head", "for offset in left, y in right prefer offset as item {}"),
    ("local shadow by the item", "let saved = 0; for x in left, y in right prefer x as saved {}"),
    ("missing array", "for x in missing, y in right prefer x as item {}"),
    ("mutable array as input", "for x in dst, y in right prefer x as item {}"),
    ("reversed formals", "for x in right, y in left prefer x as item {}"),
    ("a duplicate formal", "for x in left, y in left prefer x as item {}"),
    ("predicate sees no item binding", "for x in left, y in right prefer item as item {}"),
    ("body sees no head binding", "for x in left, y in right prefer x as item { emit dst y; }"),
    ("read-only item", "for x in left, y in right prefer x as item { set item = 2; }"),
    ("no call in the body", "for x in left, y in right prefer x as item { call helper(dst); }"),
    ("no other stream statement", "emit dst 0; for x in left, y in right prefer x as item {}")
  ] do
    expectPoolError label (poolSource 0 0 0 0 (
      "fn helper(mut array dst) steps infer { return; }
      fn bad(mut array dst, array left, array right, word offset) steps infer {" ++ body ++ "}"))
  for (label, loop) in [
    ("missing preference clause", "for x in left, y in right as item {}"),
    ("missing item binding", "for x in left, y in right prefer x <= y {}")
  ] do
    expectError label (parsePool (poolSource 0 0 0 0 (
      "fn bad(mut array dst, array left, array right) steps infer {" ++ loop ++ "}")))
  expectPoolError "the declaration must allow worst-case cursor work"
    (poolSource 0 0 0 0 (cursorMerge "at_most 5*n + 2"))
  let (entries, pool) ← preparePool (poolSource 0 0 0 0 (cursorMerge "at_most 6*n + 2"))
  let _ ← fromExcept (Pool.check entries pool)
  for (label, actuals) in [
    ("destination also used as left input", "dst, dst, right"),
    ("destination also used as right input", "dst, left, dst")
  ] do
    expectPoolError label (poolSource 40 8 0 1 (cursorMerge "infer" ++
      " draw 40; array dst; array left; array right; call merge(" ++ actuals ++
      "); drop dst; drop left; drop right;"))
  let (entries, pool) ← preparePool (poolSource 40 8 0 1 (cursorMerge "infer" ++ "
    draw 40;
    array dst;
    array src;
    push src 7;
    call merge(dst, src, src);
    drop dst;
    drop src;
  "))
  let trace ← fromExcept (Pool.trace entries pool)
  requireCheck "two read-only cursors can traverse the same handle independently"
    (trace.any (fun row => row.contains "merge(dst, src, src) -> ok" &&
      row.contains "length=2 capacity=2 words=[7, 7]"))

private def testStreamEntryGuards : IO Unit := do
  let dst : Buffer := ⟨#[⟨9, by decide⟩], 1, by decide⟩
  let left : Buffer := ⟨#[⟨1, by decide⟩], 1, by decide⟩
  let right : Buffer := ⟨#[⟨2, by decide⟩], 1, by decide⟩
  for (kind, inputDecls, inputs, body) in [
    ("scan", "array left", [left], "for item in left { emit dst item; }"),
    ("cursor", "array left, array right", [left, right],
      "for x in left, y in right prefer x <= y as item { emit dst item; }"),
    ("batch", "array left", [left], "for item in left { call append(dst, item); }")
  ] do
    let header := "(mut array dst, " ++ inputDecls ++ ", word enabled) steps infer {"
    let declarations := "
      fn append(mut array dst, word item) steps infer {
        try reserve dst else return;
        push dst item;
      }
      fn plain" ++ header ++ body ++ "}
      fn guarded" ++ header ++ "if enabled == 0 { return; }" ++ body ++ "}"
    let (_, pool) ← preparePool (poolSource 0 0 0 0 declarations)
    let names := if inputs.length == 1 then ["left"] else ["left", "right"]
    let lengths := inputs.map (·.data.size)
    let table ← fromExcept (Borrow.link pool)
    let ⟨fn, stopArgs⟩ ← fromExcept (Borrow.resolveStream table "guarded" "dst" names [0])
    let ⟨go, goArgs⟩ ← fromExcept (Borrow.resolveStream table "guarded" "dst" names [1])
    let ⟨plain, plainArgs⟩ ← fromExcept (Borrow.resolveStream table "plain" "dst" names [1])
    let stopped := fn.run dst inputs stopArgs 0
    let refused := go.run dst inputs goArgs 0
    let continued := go.run dst inputs goArgs 8
    let baseline := plain.run dst inputs plainArgs 8
    requireCheck s!"{kind} guard skips growth when there are no spare cells"
      (!stopped.result.isFull && stopped.after.data == dst.data &&
        stopped.after.capacity == dst.capacity && stopped.work == 2 && stopped.scratch == 0 &&
        refused.result.isFull)
    requireCheck s!"{kind} guard adds one step to the continuing path"
      (!continued.result.isFull && !baseline.result.isFull &&
        continued.after.data == baseline.after.data &&
        continued.after.capacity == baseline.after.capacity && continued.work == baseline.work + 1)
    let price ← fromExcept (ArrayPricing.infer pool "guarded" false)
    let plainPrice ← fromExcept (ArrayPricing.infer pool "plain" false)
    let stopQuote ← fromExcept (price.quote 1 1 lengths (some [0]))
    let goQuote ← fromExcept (price.quote 1 1 lengths (some [1]))
    let unknownQuote ← fromExcept (price.quote 1 1 lengths)
    let plainQuote ← fromExcept (plainPrice.quote 1 1 lengths (some [1]))
    requireCheck s!"{kind} price specializes the guard when its word is provided"
      (stopQuote == 2 && goQuote == plainQuote + 1 && unknownQuote == max stopQuote goQuote)

private def testSequentialStreamGuards : IO Unit := do
  let declaration := fun name budget => "fn " ++ name ++
    "(mut array dst, array src, word first, word second) returns word steps " ++ budget ++ " {
      if first == 0 { return second; }
      if second == 0 { return first + 40; }
      for item in src { emit dst item; }
      return first;
    }"
  let (entries, pool) ← preparePool (poolSource 19 4 0 1 (
    declaration "choose" "infer" ++ declaration "opaque" "at_most 100*n + 100" ++ "
    draw 19;
    array dst;
    push dst 9;
    array src;
    push src 7;
    call choose(dst, src, 0, 0);
    call choose(dst, src, 2, 0);
    drop dst;
    drop src;
  "))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "sequential guards return from the first match under an exact pool budget"
    (log.any (·.contains "choose(dst, src, 0, 0) -> ok result=0 reserved=3 spent=3 returned=0 length=1 capacity=1 words=[9]") &&
      log.any (·.contains "choose(dst, src, 2, 0) -> ok result=42 reserved=6 spent=6 returned=0 length=1 capacity=1 words=[9]") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=19 burned=0"))
  let price ← fromExcept (ArrayPricing.infer pool "choose" false)
  let firstQuote ← fromExcept (price.quote 1 1 [1] (some [0, 0]))
  let secondQuote ← fromExcept (price.quote 1 1 [1] (some [2, 0]))
  let continueQuote ← fromExcept (price.quote 1 1 [1] (some [2, 1]))
  let unknownQuote ← fromExcept (price.quote 1 1 [1])
  requireCheck "scalar guard quotes follow test order and cover all paths without words"
    (firstQuote == 3 && secondQuote == 6 && continueQuote > secondQuote &&
      unknownQuote == max firstQuote (max secondQuote continueQuote))
  let opaquePrice ← fromExcept (ArrayPricing.infer pool "opaque" false)
  let opaqueQuote ← fromExcept (opaquePrice.quote 1 1 [1] (some [0, 0]))
  let opaqueUnknown ← fromExcept (opaquePrice.quote 1 1 [1])
  requireCheck "explicit stream contracts keep their full reservation on a known early return"
    (opaqueQuote == 300 && opaqueUnknown == opaqueQuote)
  expectError "specialized stream quotes require all scalar arguments" (price.quote 1 1 [1] (some [0]))
  expectError "specialized stream quotes reject out-of-range words"
    (price.quote 1 1 [1] (some [0, radix]))
  for (label, result, body) in [
    ("stream guards require a bound word", "",
      "if missing == 0 { return; } for item in src { emit dst item; }"),
    ("stream guards precede the stream body", "",
      "for item in src { emit dst item; } if k == 0 { return; }"),
    ("word stream guards require a return value", "returns word",
      "if k == 0 { return; } for item in src { emit dst item; } return k;"),
    ("void stream guards cannot return a word", "",
      "if k == 0 { return k; } for item in src { emit dst item; }")
  ] do
    expectPoolError label (poolSource 0 0 0 0 (
      "fn bad(mut array dst, array src, word k) " ++ result ++ " steps infer {" ++ body ++ "}"))

def run : IO Unit := do
  testStreamIsolation
  testStreamBatchGrowth
  testCursorMerge
  testCursorLocals
  testCursorValidation
  testStreamEntryGuards
  testSequentialStreamGuards

end TestSuite.Streams
