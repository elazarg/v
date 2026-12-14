import TestSuite.Support

namespace TestSuite.ArrayResults
open V

private def scalarArrayFns : String := "
  fn pick(mut array buf, word w) returns word steps at_most 8*n + 6 {
    for item in buf {
      if item == 0 { return w + 1; }
    }
    return w;
  }
  fn addPicked(mut array buf, word w) returns word steps infer {
    call pick(buf, w + 2) into w;
    for item in buf { set item = item + w; }
    return w;
  }
"

private def testArrayScalarResults : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 64 7 0 2 (scalarArrayFns ++ "
    draw 64;
    array a;
    push a 7;
    push a 0;
    push a 11;
    call addPicked(a, 2);
    read a 0;
    read a 1;
    read a 2;
    drop a;
    burn 17;
  "))
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "scalar result calls reserve nested frames and credit actual unused escrow"
    (summary.contains "work<=47" && summary.contains "frames=2" &&
      summary.contains "burned=17" && summary.contains "free>=0")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "return expressions and the into assignment pay their step charges"
    (log.any (·.contains "addPicked(a, 2) -> ok result=5 reserved=53 spent=32 returned=21") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=47 burned=17"))
  requireCheck "a nested scalar return sets the caller parameter used by subsequent edits"
    (log.any (·.startsWith "read a 0 -> 12 ") && log.any (·.startsWith "read a 1 -> 5 ") &&
      log.any (·.startsWith "read a 2 -> 16 "))
  for (label, detail, steps, frames) in [
    ("nested scalar invocation needs a second frame", "needs 2 frames, capacity 1", 64, 1),
    ("scalar invocation needs the full exported bound", "need 54 free steps, only 53 guaranteed", 63, 2)
  ] do
    let body := s!"draw {steps}; array a; push a 7; push a 0; push a 11; call addPicked(a, 2); drop a;"
    let (entries, pool) ← preparePool (poolSource steps 7 0 frames (scalarArrayFns ++ body))
    expectErrorContaining label detail (Pool.check entries pool)
  let (entries, pool) ← preparePool (poolSource 8 1 0 1 (scalarArrayFns ++
    "draw 8; array a; call pick(a, 2); drop a;"))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "an empty array skips the loop and returns the explicit default"
    (log.any (·.contains "pick(a, 2) -> ok result=2 reserved=6 spent=3 returned=3") &&
      log.getLast?.any (·.contains "total host=0 free=2 work=6 burned=0"))

private def testFirstVisitBounds : IO Unit := do
  let first := "fn first(mut array a) returns word steps infer {
    for x in a { if x == 0 { return 9; } return x; }
    return 8;
  }"
  let src := fun f => poolSource 100 4 0 1 (f ++ "
    draw 100; array a; call first(a); push a 7; push a 9; call first(a); drop a;")
  let (env, pool) ← preparePool (src first)
  let summary ← fromExcept (Pool.check env pool)
  requireCheck "return on every loop path infers a uniform five-step bound"
    (summary.contains "returns word steps at_most 5 frames 1")
  let log ← fromExcept (Pool.trace env pool)
  requireCheck "empty and nonempty paths are priced independently"
    (log.any (·.contains "result=8 reserved=5 spent=3 returned=2") &&
      log.any (·.contains "result=7 reserved=5 spent=5 returned=0"))
  expectPoolError "cannot omit the visit charge" (src (first.replace "infer" "at_most 4"))
  let (_, explicitPool) ← preparePool (src (first.replace "infer" "at_most 4*n + 3"))
  let _ ← fromExcept (Pool.check env explicitPool)
  let (_, once) ← preparePool (poolSource 10 1 0 1 "
    fn inspect(mut array a) steps at_most 2*n + 1 { for x in a { return; } }
    draw 10; array a; call inspect(a); drop a;")
  let _ ← fromExcept (Pool.check env once)
  expectPoolError "conditional return alone still admits a full scan"
    (src ((first.replace "return x;" "").replace "infer" "at_most 5"))
  let (_, follow) ← preparePool (poolSource 20 1 0 1 "
    fn peek(mut array a) returns word steps at_most 6 {
      for x in a { set x = 1; return x; }
      for x in a { set x = x * x; }
      return 8;
    }
    draw 20; array a; call peek(a); drop a;")
  let _ ← fromExcept (Pool.check env follow)
  pure ()

private def testArrayScalarResultValidation : IO Unit := do
  let helpers := scalarArrayFns ++ "
    fn noop(mut array buf, word w) steps infer { return; }
    fn grow(mut array buf, word w) steps infer {
      try reserve buf else return;
      push buf w;
    }
  "
  for (label, result, body) in [
    ("scalar function must return a word", "returns word", ""),
    ("scalar return is required even when the loop has no items", "returns word",
      "for item in buf { return w; }"),
    ("untaken scalar return guard still needs a result", "returns word",
      "if w == 0 { return 1; }"),
    ("scalar function cannot return without an expression", "returns word", "return;"),
    ("void function cannot return a scalar", "", "return w;"),
    ("void call cannot assign a result", "", "call noop(buf, 1) into w;"),
    ("nested scalar call cannot discard its result", "", "call pick(buf, 1);"),
    ("into requires a word parameter destination", "", "call pick(buf, 1) into missing;"),
    ("into cannot assign the array owner", "", "call pick(buf, 1) into buf;"),
    ("successful push still needs a scalar return", "returns word",
      "try reserve buf else return; push buf w;"),
    ("growing void helper cannot run in a scalar continuation", "returns word",
      "call grow(buf, 1); return w;")
  ] do
    let declaration := "fn invalid(mut array buf, word w) " ++ result ++ " steps infer {"
    expectPoolError label (poolSource 30 8 0 3 (helpers ++ declaration ++ body ++ "}"))

private def arrayResultDeliveryFns : String := "
  fn emit(mut array buf, word w) returns word steps at_most 5 { return w; }
  fn tight(mut array buf, word w) returns word steps at_most 4 { return w; }
  fn noop(mut array buf) steps infer { return; }
  fn reserveOnly(mut array buf) steps infer { try reserve buf else return; }
"

private def testArrayResultDelivery : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 11 3 0 1 (arrayResultDeliveryFns ++ "
    draw 8;
    array a;
    queue q;
    call emit(a, 42) then push q;
    draw 3;
    pop q;
    drop q;
    drop a;
  "))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "the scalar refund alone funds a separate push to the queue"
    (log.any (·.contains "emit(a, 42) -> ok result=42 reserved=5 spent=2 returned=3") &&
      log.any (fun row => row.startsWith "push q 42 " && row.contains "free=0 ") &&
      log.any (·.startsWith "pop q -> 42 ") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=11 burned=0"))
  let selfPush := arrayResultDeliveryFns ++ "
    draw 9;
    array a;
    push a 7;
    call emit(a, 42) then push a;
    draw 1;
    drop a;
  "
  let (entries, pool) ← preparePool (poolSource 10 4 0 1 selfPush)
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "delivery can grow the same array after the scalar call returns its owner"
    (log.any (fun row => row.startsWith "push a 42 length=2 capacity=2 words=[7, 42]" &&
      row.contains "during=4") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=10 burned=0"))
  let (_, small) ← preparePool (poolSource 10 3 0 1 selfPush)
  expectErrorContaining "a self-push still needs enough cells for both buffers"
    "need 4 cells, capacity 3 (3 after + 1 temporary)" (Pool.check entries small)
  let (entries, pool) ← preparePool (poolSource 7 3 0 1 (arrayResultDeliveryFns ++ "
    draw 7;
    array a;
    queue q;
    call tight(a, 42) then push q;
    drop q;
    drop a;
  "))
  expectErrorContaining "result delivery must pay the ordinary push charge"
    "need 3 free steps, only 2 guaranteed" (Pool.check entries pool)
  for (label, body) in [
    ("a void call cannot deliver a word", "call noop(a) then push q; drop q;"),
    ("unused recovery must also reject a void delivery",
      "call reserveOnly(a) else { call noop(a) then push q; }; drop q;"),
    ("result delivery cannot use a moved-from destination",
      "move q r; call emit(a, 42) then push q; drop r;")
  ] do
    expectPoolError label (poolSource 20 4 0 1
      (arrayResultDeliveryFns ++ "draw 20; array a; queue q; " ++ body ++ "drop a;"))

private def fallibleArrayResultFns : String := "
  fn append(mut array buf, word item) returns word steps infer {
    try reserve buf else return;
    push buf item;
    return item;
  }
  fn guarded(mut array buf, word item) returns word steps infer {
    if item == 0 { return 19; }
    try reserve buf else return;
    push buf item;
    return item;
  }
"

private def testFallibleArrayResults : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 18 6 0 1 (fallibleArrayResultFns ++ "
    draw 13;
    array a;
    push a 7;
    array blocker;
    push blocker 0;
    queue q;
    call append(a, 3) then push q else { push q 99; };
    draw 5;
    read a 0;
    pop q;
    drop q;
    drop a;
    drop blocker;
  "))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "reserve refusal returns the unchanged array without a scalar result"
    (log.any (fun row => row.contains "append(a, 3) -> full reserved=5 spent=2 returned=3" &&
      !row.contains "result=") &&
      log.any (·.startsWith "read a 0 -> 7 length=1 capacity=1 "))
  requireCheck "only the refusal fallback receives control and can spend its refund"
    (log.any (fun row => row.startsWith "push q 99 " && row.contains "free=0 ") &&
      log.any (·.startsWith "pop q -> 99 ") &&
      !log.any (·.startsWith "push q 3 ") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=18 burned=0"))

  let (entries, pool) ← preparePool (poolSource 30 6 0 1 (fallibleArrayResultFns ++ "
    draw 30;
    array a;
    push a 7;
    queue q;
    call append(a, 3) then push q else { burn 1; };
    pop a;
    call append(a, 5) then push q else { burn 1; };
    read a 1;
    pop q;
    pop q;
    drop q;
    drop a;
  "))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "fallible word append returns its result with or without growth"
    (log.any (fun row => row.contains "append(a, 3) -> ok result=3 reserved=5 spent=5 returned=0" &&
      row.contains "during=5") &&
      log.any (·.contains "append(a, 5) -> ok result=5 reserved=4 spent=4 returned=0") &&
      log.any (·.startsWith "read a 1 -> 5 length=2 capacity=2 "))
  let [first, second] := log.filter (·.startsWith "pop q ->")
    | throw (IO.userError "expected both append results in the queue")
  requireCheck "successful delivery enqueues scalar results and skips recovery"
    (first.startsWith "pop q -> 3 " && second.startsWith "pop q -> 5 " &&
      log.getLast?.any (·.contains "total host=0 free=3 work=27 burned=0"))

  let (entries, pool) ← preparePool (poolSource 7 1 0 1 (fallibleArrayResultFns ++
    "draw 7; array a; call guarded(a, 0); drop a;"))
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "a scalar guard can return before a reserve without changing the array"
    (log.any (·.contains "guarded(a, 0) -> ok result=19 reserved=5 spent=3 returned=2 length=0 capacity=0") &&
      log.getLast?.any (·.contains "total host=0 free=1 work=6 burned=0"))

  let (entries, pool) ← preparePool (poolSource 12 4 0 1 (fallibleArrayResultFns ++ "
    draw 7;
    array a;
    queue q;
    call append(a, 3) then push q else { draw 5; };
    drop q;
    drop a;
  "))
  expectErrorContaining "a delivery push failure is not an allocation refusal"
    "need 3 free steps, only 0 guaranteed" (Pool.check entries pool)
  expectPoolError "binding a growing result requires try call"
    (poolSource 20 8 0 2 (fallibleArrayResultFns ++ "
      fn invalid(mut array buf, word item) returns word steps infer {
        call append(buf, item) into item;
        return item;
      }
    "))

private def testForwardResults : IO Unit := do
  let helpers := fallibleArrayResultFns ++ "
    fn readWord(mut array a, word x) returns word steps infer { return x; }
    fn noop(mut array a) steps infer {}
    fn through(mut array a, word x) returns word steps infer {
      set x = x + 1;
      return call readWord(a, x);
    }
    fn pass(mut array a, word x) returns word steps infer {
      if x == 7 { return 3; }
      return call append(a, x);
    }
  "
  let (entries, pool) ← preparePool (poolSource 40 1 0 2 (helpers ++ "
    draw 40; array a;
    call through(a, 4294967295);
    call pass(a, 7);
    call pass(a, 8) else { burn 1; };
    drop a;"))
  let trace ← fromExcept (Pool.trace entries pool)
  requireCheck "forwarding preserves the word and distinguishes guarded success from refusal"
    (trace.any (·.contains "through(a, 4294967295) -> ok result=0 reserved=9 spent=9") &&
      trace.any (·.contains "pass(a, 7) -> ok result=3 reserved=8 spent=3") &&
      trace.any (·.contains "pass(a, 8) -> full reserved=8 spent=6 returned=2"))
  for body in ["return call noop(a);", "return call through(a);",
               "return call pass(a, 0); return 1;", "set x = 0; return call pass(a, x);",
               "for w in a { return call readWord(a, w); } return x;"] do
    expectPoolError "invalid result forwarding" (poolSource 0 0 0 0 (helpers ++
      "fn bad(mut array a, word x) returns word steps infer {" ++ body ++ "}"))
  expectPoolError "void caller cannot forward a word" (poolSource 0 0 0 0 (helpers ++
    "fn bad(mut array a) steps infer { return call readWord(a, 0); }"))

private def testArrayShiftedBounds : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 12 2 0 1 "
    fn walkWords(mut array buf) steps at_most n*n + 1 { for digit in buf {} }
    fn macWords(mut array buf, word factor, word carry) steps at_most n*n + 2 {
      for digit in buf { mac digit factor carry; }
    }
    draw 12;
    array a;
    push a 7;
    call walkWords(a);
    call macWords(a, 2, 3);
    read a 0;
    drop a;
  ")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "shifted budgets also certify ordinary array loops"
    (log.any (·.startsWith "read a 0 -> 17 ") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=12 burned=0"))
  expectPoolError "array shifted budget must also cover zero elements"
    (poolSource 0 0 0 0 "fn bad(mut array buf) steps at_most n*n + n { for digit in buf {} }")
  let writes := String.intercalate " " (List.replicate 9 "set digit = 0;")
  expectPoolError "array budget outside the default shift search"
    (poolSource 0 0 0 0 (
      "fn bad(mut array buf, word factor, word carry) steps at_most n*n + 101 { for digit in buf {" ++
        writes ++ "mac digit factor carry; } }"))

private def testBorrowedLocals : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 80 1 0 1 "
    fn calculate(mut array buf, word seed) returns word steps infer {
      let first = seed + 1;
      state acc {
        saved = first;
        value = acc.saved + 1;
      }
      let next = acc.value + 1;
      set acc.value = next + acc.saved;
      return acc.value;
    }
    draw 80;
    array buf;
    call calculate(buf, 3);
    call calculate(buf, 7);
    call calculate(buf, 3);
    drop buf;
  ")
  let trace ← fromExcept (Pool.trace entries pool)
  let calls := trace.filter (·.startsWith "call calculate")
  let [first, second, third] := calls
    | throw (IO.userError "expected three calls with fresh local words")
  requireCheck "locals initialize in order and private fields reset on every call"
    (first.contains "calculate(buf, 3) -> ok result=10" &&
      second.contains "calculate(buf, 7) -> ok result=18" &&
      third.contains "calculate(buf, 3) -> ok result=10")
  for (label, body) in [
    ("local initializer cannot read a later local",
      "let first = later; let later = 1; return first;"),
    ("state member cannot read a later member",
      "state acc { first = acc.later; later = 1; } return acc.first;")
  ] do
    expectPoolError label (poolSource 0 0 0 0 (
      "fn bad(mut array buf) returns word steps infer {" ++ body ++ "}"))
  expectPoolError "state fields are private to the declaring function"
    (poolSource 0 0 0 0 "
      fn owner(mut array buf) returns word steps infer {
        state acc { secret = 5; }
        return acc.secret;
      }
      fn bad(mut array buf) returns word steps infer { return acc.secret; }
    ")

private def testGrowthContinuation : IO Unit := do
  let (decls, .pool pool) ← Library.load "examples/library/continued.v"
    | throw (IO.userError "expected a pool for the continuation example")
  let entries ← fromExcept (check decls)
  let trace ← fromExcept (Pool.trace entries pool)
  let [refusal, success] := trace.filter (·.startsWith "call appendAndVerify")
    | throw (IO.userError "expected a refusal and a retry")
  requireCheck "failed continuation preserves the owner and skips result delivery"
    (refusal.contains "-> full" && refusal.contains "words=[4294967295]" &&
      !(refusal.contains "result=") &&
      (trace.filter (·.startsWith "pop checks ->")).length == 1)
  requireCheck "retry scans the new element and routes the verified result"
    (success.contains "-> ok result=0" && success.contains "words=[4294967295, 1]" &&
      trace.any (·.startsWith "pop checks -> 0 "))
  let direct ← fromExcept (Borrow.linkWith false pool)
  let inlined ← fromExcept (Borrow.linkWith true pool)
  let ⟨directFn, directArgs⟩ ← fromExcept (Borrow.resolve direct "appendAndVerify" [1])
  let ⟨inlineFn, inlineArgs⟩ ← fromExcept (Borrow.resolve inlined "appendAndVerify" [1])
  let input := (Buffer.empty.push ⟨10, by decide⟩).after
  let returned := directFn.code.run input directArgs 2
  let inlinedResult := inlineFn.code.run input inlineArgs 2
  requireCheck "both lowerings return the scalar produced by scanning the grown buffer"
    (returned.result.word?.map Fin.val == some 0 &&
      inlinedResult.result.word?.map Fin.val == some 0 &&
      returned.after.data.toList.map Fin.val == [10, 1] &&
      inlinedResult.after.data.toList.map Fin.val == [10, 1] &&
      returned.after.capacity == inlinedResult.after.capacity &&
      returned.scratch == inlinedResult.scratch)
  requireCheck "inline continuation removes three nested dispatch steps and frames"
    (returned.work == inlinedResult.work + 3 &&
      returned.peak.val == 3 && inlinedResult.peak.val == 0)
  let declined := directFn.code.run input directArgs 1
  let inlinedDecline := inlineFn.code.run input inlineArgs 1
  requireCheck "both lowerings keep the original owner on allocation refusal"
    (declined.full && inlinedDecline.full &&
      declined.result.word?.isNone && inlinedDecline.result.word?.isNone &&
      declined.after.data.toList.map Fin.val == [10] &&
      inlinedDecline.after.data.toList.map Fin.val == [10] &&
      declined.after.capacity == input.capacity && inlinedDecline.after.capacity == input.capacity &&
      declined.scratch == 0 && inlinedDecline.scratch == 0)
  requireCheck "inline refusal removes only the dispatches reached before the failure"
    (declined.work == inlinedDecline.work + 2 &&
      declined.peak.val == 2 && inlinedDecline.peak.val == 0)
  for (label, body) in [
    ("fallible word call must bind its result",
      "try call append(buf, item) else return; return item;"),
    ("fallible word call must bind an existing word",
      "try call append(buf, item) into missing else return; return item;"),
    ("post-growth continuation cannot reserve again",
      "try call append(buf, item) into item else return; try reserve buf else return; return item;")
  ] do
    expectPoolError label (poolSource 0 0 0 0 (fallibleArrayResultFns ++
      "fn bad(mut array buf, word item) returns word steps infer {" ++ body ++ "}"))

def run : IO Unit := do
  testArrayScalarResults
  testFirstVisitBounds
  testArrayScalarResultValidation
  testArrayResultDelivery
  testFallibleArrayResults
  testForwardResults
  testArrayShiftedBounds
  testBorrowedLocals
  testGrowthContinuation

end TestSuite.ArrayResults
