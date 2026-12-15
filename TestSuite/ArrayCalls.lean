import TestSuite.Support
import V.StrideEdit

namespace TestSuite.ArrayCalls
open V

private def typedUpdate : String := "
  fn update(mut array buf, word factor, word carry) steps at_most 3*n + 7 {
    try reserve buf else return;
    for digit in buf { mac digit factor carry; }
    if carry == 0 { return; }
    push buf carry;
  }
"

private def testArrayCallFallback : IO Unit := do
  let initial := "array a; push a 7; array temp; push temp 0; "
  let (entries, pool) ← preparePool (poolSource 22 5 0 1 (typedUpdate ++ "draw 22; " ++
    initial ++ "
    call update(a, 1, 2) else {
      read a 0;
      drop temp;
      call update(a, 1, 2) else { burn 1; };
    };
    read a 0;
    drop a;
    burn 1;
  "))
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "a failed reservation and its successful retry settle their actual work"
    (summary.contains "work<=21" && summary.contains "free>=0" &&
      summary.contains "burned=1" && summary.contains "frames=1")
  let log ← fromExcept (Pool.trace entries pool)
  let [before, after] := log.filter (·.startsWith "read a 0 ->")
    | throw (IO.userError "expected a read in the reserve fallback and one after retry")
  requireCheck "failed reservation leaves the original owner and word available"
    (before.startsWith "read a 0 -> 7 " && before.contains "capacity=1")
  requireCheck "retry uses the space released by the fallback and keeps reserved capacity"
    (after.startsWith "read a 0 -> 9 " && after.contains "capacity=2")
  requireCheck "a successful retry skips its fallback"
    (log.getLast?.any (·.contains "total host=0 free=0 work=21 burned=1"))
  expectPoolError "allocation failure needs a caller fallback"
    (poolSource 22 5 0 1 (typedUpdate ++ "draw 22; " ++ initial ++
      "call update(a, 1, 2); drop a; drop temp;"))
  let (entries, pool) ← preparePool (poolSource 14 4 0 1 (typedUpdate ++ "
    draw 14;
    array a;
    push a 4294967295;
    call update(a, 4294967295, 4294967295);
    read a 0;
    read a 1;
    drop a;
  "))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "a successful reserve permits a maximum carry push"
    (log.any (·.startsWith "read a 0 -> 0 ") &&
      log.any (·.startsWith "read a 1 -> 4294967295 ") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=14 burned=0"))

private def testArrayCallEscrow : IO Unit := do
  let padded := "fn padded(mut array buf) steps at_most 20 { return; } "
  let twice := "array a; call padded(a); call padded(a); drop a; "
  let (entries, pool) ← preparePool (poolSource 24 1 0 1
    (padded ++ "draw 24; " ++ twice ++ "burn 18;"))
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "consecutive calls can reuse the unused advertised escrow immediately"
    (summary.contains "work<=6" && summary.contains "free>=0" &&
      summary.contains "burned=18" && summary.contains "frames=1")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "calls return all 19 unused steps from the 20-step contracts"
    ((log.filter (·.contains "returned=19")).length == 2)
  expectPoolError "a cheap second call still needs its full advertised escrow"
    (poolSource 23 1 0 1 (padded ++ "draw 23; " ++ twice))
  expectPoolError "a typed array call needs one frame even if it returns immediately"
    (poolSource 24 1 0 0 (padded ++ "draw 24; " ++ twice))

private def testArrayCallEarlyReturn : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 17 4 0 1 "
    fn prefix(mut array buf, word factor, word carry) steps at_most 4*n + 2 {
      for digit in buf {
        if carry == 0 { return; }
        mac digit factor carry;
      }
      return;
    }
    draw 17;
    array a;
    push a 7;
    push a 99;
    call prefix(a, 2, 1);
    read a 0;
    read a 1;
    drop a;
  ")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "early return commits visited digits and skips untouched digits"
    (log.any (·.startsWith "read a 0 -> 15 ") && log.any (·.startsWith "read a 1 -> 99 "))
  requireCheck "loop return charges visited iterations and skips the trailing statement"
    (log.getLast?.any (·.contains "total host=0 free=0 work=17 burned=0"))

private def testArrayCallPreReserveGuard : IO Unit := do
  let declaration := "
    fn maybeAppend(mut array buf, word carry) steps infer {
      if carry == 0 { return; }
      try reserve buf else return;
      push buf carry;
    }
  "
  let (entries, pool) ← preparePool (poolSource 5 1 0 1
    (declaration ++ "draw 5; array a; call maybeAppend(a, 0); drop a;"))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "a pre-reserve guard returns from a zero-length array with no spare cells"
    (log.any (·.contains "maybeAppend(a, 0) -> ok reserved=3 spent=2 returned=1 length=0 capacity=0") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=5 burned=0"))
  let (entries, pool) ← preparePool (poolSource 7 2 0 1
    (declaration ++ "draw 7; array a; call maybeAppend(a, 99); read a 0; drop a;"))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "a zero-length array can reserve its first cell and append"
    (log.any (·.startsWith "read a 0 -> 99 length=1 capacity=1 ") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=7 burned=0"))
  for (label, detail, recovery) in [
    ("unknown function in unused recovery", "unknown array function 'missing'", "call missing(a);"),
    ("unknown worker in unused recovery", "unknown function 'missing'", "spawn j missing(0, 0);"),
    ("unknown worker under nested recovery", "unknown function 'missing'",
      "call maybeAppend(a, 0) else { spawn j missing(0, pop q); };"),
    ("wrong arity in unused recovery", "'maybeAppend' expects 1 word arguments, got 0",
      "call maybeAppend(a);")
  ] do
    let (entries, pool) ← preparePool (poolSource 5 1 0 1 (declaration ++
      "draw 5; array a; call maybeAppend(a, 0) else {" ++ recovery ++ "}; drop a;"))
    expectErrorContaining label detail (Pool.check entries pool)
    expectErrorContaining label detail (Pool.trace entries pool)
  let (entries, pool) ← preparePool ("fn worker(n) steps infer { inc; }" ++
    poolSource 5 1 0 1 (declaration ++
      "draw 5; array a; call maybeAppend(a, 0) else { spawn j worker(0, pop q); }; drop a;"))
  let _ ← fromExcept (Pool.check entries pool)
  pure ()

private def testArrayCallValidation : IO Unit := do
  for (label, detail, signature, steps, body) in [
    ("array and word parameters cannot alias", "parameter names must be distinct",
      "mut array buf, word buf", "30", "return;"),
    ("word parameters must be distinct", "parameter names must be distinct",
      "mut array buf, word carry, word carry", "30", "return;"),
    ("loop word cannot shadow a parameter", "loop item 'digit' shadows a parameter",
      "mut array buf, word digit", "30",
      "for digit in buf { return; }"),
    ("mac factor cannot alias its mutable carry", "factor and carry must be distinct",
      "mut array buf, word carry", "30*n + 30",
      "for digit in buf { mac digit carry carry; }"),
    ("mac requires a word factor", "unknown word 'buf'",
      "mut array buf, word carry", "30*n + 30",
      "for digit in buf { mac digit buf carry; }"),
    ("reserve must precede any loop writes", "reserve must precede the function tail",
      "mut array buf, word factor, word carry", "30*n + 30",
      "for digit in buf { mac digit factor carry; } try reserve buf else return;"),
    ("reserve cannot invalidate a borrowed digit", "cannot reserve or push while borrowing",
      "mut array buf", "30*n + 30", "for digit in buf { try reserve buf else return; }"),
    ("an array function may reserve only once", "may occur only once", "mut array buf", "30*n + 30",
      "try reserve buf else return; try reserve buf else return;"),
    ("push requires a successful reserve", "push requires a successful reserve",
      "mut array buf, word carry", "30", "push buf carry;"),
    ("an append consumes its spare slot", "push requires a successful reserve",
      "mut array buf, word carry", "30*n + 30",
      "try reserve buf else return; push buf carry; set carry = 0; push buf carry;"),
    ("the function budget must cover its reserve", "by coefficient comparison", "mut array buf", "1",
      "try reserve buf else return;")
  ] do
    let signature := s!"fn invalid({signature}) steps at_most {steps} "
    let (entries, pool) ← preparePool (poolSource 30 8 0 1 (signature ++ "{" ++ body ++ "}"))
    expectErrorContaining label detail (Pool.check entries pool)
  for (label, body) in [
    ("typed call cannot borrow a queue", "queue a; call update(a, 1, 2); drop a;"),
    ("typed call requires exactly the declared word parameters", "array a; call update(a, 1); drop a;"),
    ("typed call rejects a 33-bit word", "array a; call update(a, 4294967296, 0); drop a;"),
    ("typed call cannot reuse a moved handle",
      "array a; move a b; call update(a, 1, 2); drop b;")
  ] do
    expectPoolError label (poolSource 30 8 0 1 (typedUpdate ++ "draw 30; " ++ body))

private def testArrayWordArithmetic : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 89 7 0 1 "
    fn wordRules(mut array buf, word scratch) steps at_most 23*n + 5 {
      set scratch = scratch - 1;
      for digit in buf {
        set digit = ((digit * 2 + scratch) / 2) + (digit % 0) + (digit / 0);
        set digit = digit + (scratch % 2);
      }
    }
    draw 89;
    array a;
    push a 1;
    push a 2147483648;
    push a 4294967295;
    call wordRules(a, 0);
    read a 0;
    read a 1;
    read a 2;
    drop a;
  ")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "word expressions wrap intermediate operations and define division by zero"
    (log.any (·.startsWith "read a 0 -> 2 ") &&
      log.any (·.startsWith "read a 1 -> 0 ") &&
      log.any (·.startsWith "read a 2 -> 2147483646 "))
  requireCheck "word assignments charge each expression node and the write"
    (log.any (·.contains "wordRules(a, 0) -> ok reserved=74 spent=74 returned=0") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=89 burned=0"))

private def arrayComposition : String := "
  fn leaf(mut array buf, word delta) steps at_most 5*n + 10 {
    set delta = delta + 1;
    for digit in buf { set digit = digit + delta; }
    return;
  }
  fn relay(mut array buf, word delta) steps infer {
    call leaf(buf, delta + 2);
    return;
  }
  fn outer(mut array buf, word delta) steps infer {
    call relay(buf, delta);
    for digit in buf { set digit = digit + delta; }
    call leaf(buf, delta);
  }
"

private def testArrayComposition : IO Unit := do
  let body := "array a; push a 10; call outer(a, 3); read a 0; drop a; "
  let (entries, pool) ← preparePool (poolSource 49 2 0 3
    (arrayComposition ++ "draw 49; " ++ body ++ "burn 6;"))
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "nested call frames add and sibling calls reuse that capacity"
    (summary.contains "work<=43" && summary.contains "frames=3" && summary.contains "free>=0")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "callee return is local and changes to word arguments remain local"
    (log.any (·.startsWith "read a 0 -> 23 "))
  requireCheck "nested padded budgets refund slack and argument expressions charge by node"
    (log.any (·.contains "outer(a, 3) -> ok reserved=45 spent=37 returned=8") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=43 burned=6"))
  let (_, shallow) ← preparePool (poolSource 49 2 0 2 (arrayComposition ++ "draw 49; " ++ body))
  expectErrorContaining "each active nested call needs its own frame"
    "needs 3 frames, capacity 2" (Pool.check entries shallow)
  let (_, short) ← preparePool (poolSource 48 2 0 3 (arrayComposition ++ "draw 48; " ++ body))
  expectErrorContaining "nested actual work cannot substitute for advertised escrow"
    "need 46 free steps, only 45 guaranteed" (Pool.check entries short)

private def arrayDelegation : String := "
  fn bump(mut array buf, word delta) steps infer {
    for digit in buf { set digit = digit + delta; }
  }
  fn grow(mut array buf, word carry) steps infer {
    try reserve buf else return;
    call bump(buf, 1);
    push buf carry;
  }
  fn delegate(mut array buf, word carry) steps infer {
    if carry == 0 { return; }
    call grow(buf, carry);
  }
"

private def testArrayDelegatedGrowth : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 30 4 0 3 (arrayDelegation ++ "
    draw 30;
    array a;
    push a 7;
    queue temp;
    call delegate(a, 99) else {
      read a 0;
      drop temp;
      call delegate(a, 99);
    };
    read a 0;
    read a 1;
    drop a;
  "))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "allocation failure propagates through delegation without performing edits"
    (log.any (·.contains "delegate(a, 99) -> full reserved=14 spent=5 returned=9") &&
      log.any (·.startsWith "read a 0 -> 7 length=1 capacity=1 "))
  requireCheck "retry reserves before the fixed helper edits and uses its reserved slot"
    (log.any (·.contains "delegate(a, 99) -> ok reserved=14 spent=14 returned=0") &&
      log.any (·.startsWith "read a 0 -> 8 length=2 capacity=2 ") &&
      log.any (·.startsWith "read a 1 -> 99 length=2 capacity=2 ") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=30 burned=0"))
  expectPoolError "a delegated reserve failure also needs a pool fallback"
    (poolSource 30 4 0 3 (arrayDelegation ++
      "draw 30; array a; push a 7; queue temp; call delegate(a, 99); drop temp; drop a;"))

private def testArrayCompositionValidation : IO Unit := do
  for (label, detail, body) in [
    ("unknown helper", "unknown array function 'missing'", "call missing(buf, 1);"),
    ("array functions cannot recurse", "unknown array function 'bad'", "call bad(buf, 1);"),
    ("array functions cannot reference a later declaration", "unknown array function 'later'",
      "call later(buf, 1);"),
    ("helper must receive the currently borrowed array", "'delta' is not the borrowed array 'buf'",
      "call bump(delta, 1);"),
    ("helper needs all its word arguments", "'bump' expects 1 word arguments, got 0", "call bump(buf);"),
    ("array cannot be used as a word argument", "unknown word 'buf'", "call bump(buf, buf);"),
    ("word assignment needs a word destination", "unknown word 'buf'", "set buf = 1;"),
    ("word expression rejects literals beyond 32 bits", "word literal 4294967296 exceeds 4294967295",
      "set delta = 4294967296;"),
    ("helper cannot reborrow the array inside an element loop", "cannot reborrow an array",
      "for item in buf { call bump(buf, item); }"),
    ("loop element does not escape into helper arguments", "unknown word 'item'",
      "for item in buf {} call bump(buf, item);"),
    ("plain call cannot resume after a growing helper", "use 'try call ... else return'",
      "call grow(buf, delta); return;"),
    ("growing helper cannot follow mutation", "use 'try call ... else return'",
      "set delta = 1; call grow(buf, delta);"),
    ("growing helper cannot run after the caller reserves space", "delegate before any edits",
      "try reserve buf else return; call grow(buf, delta);")
  ] do
    let (entries, pool) ← preparePool (poolSource 30 8 0 3 (arrayDelegation ++
      "fn bad(mut array buf, word delta) steps infer {" ++ body ++ "} " ++
      "fn later(mut array buf, word delta) steps infer { return; }"))
    expectErrorContaining label detail (Pool.check entries pool)

/-- The pool admits against the full depth. Inspect the body receipt
    separately to distinguish skipped, inlined and dispatched calls. -/
private def testIndexedCall : IO Unit := do
  let (_, pool) ← preparePool (← IO.FS.readFile "examples/library/shipping.v")
  let stock : Buffer := ⟨#[⟨8, by decide⟩, ⟨17, by decide⟩], 4, by decide⟩
  for inlineCalls in [false, true] do
    let table ← fromExcept (Borrow.linkWith inlineCalls pool)
    let dispatch := if inlineCalls then 0 else 1
    for bin in [1, 2] do
      let ⟨fn, args⟩ ← fromExcept (Borrow.resolve table "unitsShipped" [bin])
      let out := fn.code.run stock args 0
      let hit := bin == 1
      requireCheck "the caller reads the helper's edit through its retained position"
        (out.after.data.toList.map Fin.val == (if hit then [8, 5] else [8, 17]) &&
          out.result.word?.map Fin.val == some (if hit then 12 else 0) &&
          out.after.capacity == 4 && out.scratch == 0)
      requireCheck "only a reached direct call uses a child frame and a dispatch step"
        (fn.code.depth == dispatch && out.peak.val == (if hit then dispatch else 0) &&
          out.work == (if hit then 27 + dispatch else 10))

/-- Check the two source trees in the loop proof against the example
    and its original load/store pair. Strip only source locations. -/
private def testStrideEdit : IO Unit := do
  let meterSource ← IO.FS.readFile "examples/library/stride-edit.v"
  let original := meterSource.replace "call clearAt(meters, pos + 1) into count;"
    "load meters[slot] into count; store meters[slot] 0;"
  for extracted in [false, true] do
    let (_, pool) ← preparePool (if extracted then meterSource else original)
    let fns := if extracted then pool.functions else pool.functions.drop 1
    let actual := fns.map fun f => { f with source := {} }
    let expected := (Borrow.StrideEdit.source extracted).functions
    requireCheck "the meter example matches the declarations in the refinement proof"
      (reprStr actual == reprStr expected)

private def testPricingModes : IO Unit := do
  let choices := ArrayPricing.Mode.choices
  requireCheck "named targets cover both call and loop choices"
    (choices.map ArrayPricing.Mode.name == ["direct", "inline", "direct-all", "inline-all"])
  for choice in choices do
    requireCheck s!"round trip for {choice.name}"
      (ArrayPricing.Mode.parse choice.name == some choice)
  for invalid in ["auto", "inlined", "direct-all-all"] do
    requireCheck "only exact named targets parse" (ArrayPricing.Mode.parse invalid).isNone

def run : IO Unit := do
  testPricingModes
  testIndexedCall
  testStrideEdit
  testArrayCallFallback
  testArrayCallEscrow
  testArrayCallEarlyReturn
  testArrayCallPreReserveGuard
  testArrayCallValidation
  testArrayWordArithmetic
  testArrayComposition
  testArrayDelegatedGrowth
  testArrayCompositionValidation

end TestSuite.ArrayCalls
