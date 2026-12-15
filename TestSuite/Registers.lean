import TestSuite.Support

namespace TestSuite.Registers
open V

private def checked (source : String) : IO (List Entry) :=
  fromExcept ((parse source).bind check)

private def testNested : IO Unit := do
  -- Check a high-degree summary without running exponentially many ticks.
  let depth := 128
  let body := (List.range depth).foldl (fun acc _ => "repeat n {" ++ acc ++ "}") "inc;"
  let [deep] ← checked ("fn deep(n) steps infer {" ++ body ++ "}")
    | throw (IO.userError "expected one nested summary")
  for n in [0, 1, 2, 3] do
    let expected := (List.range depth).foldl (fun inner _ => 1 + n * (1 + inner)) 1
    requireCheck "nested repeat matches the setup and visit recurrence"
      (deep.precise && deep.bound.eval n 0 == expected && deep.bound.eval n 1 == expected)

  let decls ← fromExcept (parse "
    // Call overhead and iteration overhead both count.
    fn step(n) steps exact 1 { inc; }
    fn nested(n) steps exact 1 + n * (2 + n * 3) {
      repeat n { repeat n { call step; } }
    }
  ")
  let entries ← fromExcept (check decls)
  requireCheck "source order" (entries.map (·.name) == ["step", "nested"])
  let some nested := entries[1]? | throw (IO.userError "missing nested summary")
  requireCheck "nested exact summary" nested.precise
  requireCheck "nested bound at two" (nested.bound.eval 2 0 == 17)
  requireCheck "nested bound at three" (nested.bound.eval 3 0 == 34)
  requireCheck "insufficient fuel" (nested.code.run 2 10 16 == none)
  requireCheck "exact fuel" (nested.code.run 2 10 17 == some (14, 0))
  requireCheck "extra fuel" (nested.code.run 2 10 21 == some (14, 4))
  requireCheck "zero repeats cost their setup" (nested.code.run 0 10 1 == some (10, 0))

  let target ← match parseCostExpr "2*n*n + 2*n + 1" with
    | .ok cost => pure cost
    | .error message => throw (IO.userError message)
  requireCheck "parsed quadratic target" (target.eval 2 == 13 && target.eval 3 == 25)
  expectError "direct lowering exceeds tighter target"
    (Backend.direct.compile nested.code (.atMost target))
  let inlining := { Backend.direct with inlineCalls := true }
  let bounded ← match inlining.compile nested.code (.atMost target) with
    | .ok output => pure output.val
    | .error message => throw (IO.userError message)
  requireCheck "inlining meets tighter target" (!bounded.precise && bounded.bound.eval 2 0 == 13)
  requireCheck "inlined run preserves result and remaining fuel"
    (bounded.code.run 2 10 16 == some (14, 3))
  let inferred ← match inlining.compile nested.code .infer with
    | .ok output => pure output.val
    | .error message => throw (IO.userError message)
  requireCheck "inlined cost infers an exact target"
    (inferred.precise && inferred.bound.eval 2 0 == 13 && inferred.bound.eval 3 0 == 25)
  requireCheck "inlined run with exact fuel" (inferred.code.run 2 10 13 == some (14, 0))

  let choices := [("direct", Backend.direct), ("inline", inlining)]
  let selected ← fromExcept (Sharing.search choices decls "nested" (.atMost target) (some 0))
  requireCheck "the selected implementation meets both caps and runs with the same result"
    (selected.mode == "inline" && selected.target.code.runStack 2 0 10 13 == some (14, 0) &&
      selected.inferred.source.code.runStack 2 1 10 17 == some (14, 0))
  let padded ← fromExcept (Sharing.search choices decls "nested" (.atMost (.add target (.lit 1))) (some 2))
  requireCheck "inferred price and requested interface stay separate"
    (padded.inferred.target.bound.eval 2 0 == 13 && padded.inferred.target.frames == 0 &&
      padded.target.frames == 2 && padded.target.code.runStack 2 2 10 14 == some (14, 1))
  let invalid ← fromExcept (parse "fn bad(n) steps at_most 0 { inc; }")
  expectErrorContaining "optimization cannot bypass a source contract" "in bad: cannot prove"
    (Sharing.search choices invalid "bad" .infer none)

private def testInferredContract : IO Unit := do
  let body := "{ repeat n { repeat n { inc; } } }"
  let inferred ← checked ("fn nested(n) steps infer " ++ body)
  let [nested] := inferred | throw (IO.userError "missing inferred quadratic summary")
  requireCheck "inferred cost is exact" nested.precise
  requireCheck "inferred quadratic cost" (nested.bound.eval 3 0 == 25)
  let certified ← checked (s!"fn nested(n) steps exact {nested.bound.pretty} " ++ body)
  let [exactNested] := certified | throw (IO.userError "missing certified quadratic summary")
  requireCheck "printed quadratic cost works as an exact contract" exactNested.precise
  requireCheck "copied contract keeps the same cost"
    (exactNested.bound.eval 5 0 == nested.bound.eval 5 0)

private def testCoefficientComparison : IO Unit := do
  let entries ← checked "
    fn ticks(n) steps at_most n*n + 1 { repeat n {} }
    fn increments(n) steps at_most n*n + 2 { repeat n { inc; } }
  "
  requireCheck "shifted coefficient comparison checks two non-coefficientwise upper bounds"
    (entries.map (fun e => e.bound.eval 1 0) == [2, 3])
  expectError "comparison must include the zero case separately from the shift"
    ((parse "fn bad(n) steps at_most n*n + n { repeat n {} }").bind check)
  let rising ← fromExcept (parseCostExpr "4*n")
  let crossing ← fromExcept (parseCostExpr "n*n + 3")
  requireCheck "a matching tail cannot hide a failed intermediate size"
    ((rising.verifyCut crossing 4).isNone && (rising.boundFailure crossing).contains "at n=2")
  let copies := String.intercalate " " (List.replicate 19 "inc;")
  -- This inequality is equivalent to (n - 10)^2 ≥ 0 over the integers.
  let body := "fn bounded(n) steps at_most n*n + 101 { repeat n {" ++ copies ++ "} }"
  expectError "pointwise-valid budget outside the default shift search" ((parse body).bind check)
  let left ← fromExcept (parseCostExpr "20*n + 1")
  let right ← fromExcept (parseCostExpr "n*n + 101")
  requireCheck "an explicit shift proves the same inequality outside the default search"
    ((left.proveBound right).isNone && (left.verifyCut right 10).isSome &&
      (left.boundFailure right).contains "unresolved")

private def testCallChain : IO Unit := do
  let depth := 40
  let declarations := (List.range depth).map fun i =>
    s!"fn chain{i + 1}(n) steps infer " ++ "{" ++ s!" call chain{i}; call chain{i}; " ++ "}"
  let source := String.intercalate "\n" ("fn chain0(n) steps infer { repeat n { inc; } }" ::
    declarations)
  let decls ← fromExcept (parse source)
  let direct ← fromExcept (Sharing.checkAndLower Backend.direct decls)
  let inline ← fromExcept (Sharing.checkAndLower { Backend.direct with inlineCalls := true } decls)
  let some directLast := direct[depth]? | throw (IO.userError "missing final direct chain entry")
  let some inlineLast := inline[depth]? | throw (IO.userError "missing final inline chain entry")
  let factor := 2 ^ depth
  requireCheck "both backends preserve source order"
    (direct.map (·.source.name) == decls.map (·.name) &&
      inline.map (·.source.name) == decls.map (·.name))
  requireCheck "source and target chain summaries remain exact"
    (directLast.source.precise && inlineLast.source.precise &&
      directLast.target.precise && inlineLast.target.precise)
  requireCheck "source chain keeps its compact linear cost"
    (directLast.source.bound.eval 0 0 == 3 * factor - 2 &&
      inlineLast.source.bound.eval 3 0 == 9 * factor - 2)
  requireCheck "direct chain keeps call work and depth"
    (directLast.target.bound.eval 0 0 == 3 * factor - 2 &&
      directLast.target.bound.eval 3 0 == 9 * factor - 2 &&
      directLast.source.frames == depth && directLast.target.frames == depth)
  requireCheck "inline chain removes call work and frames"
    (inlineLast.target.bound.eval 0 0 == factor && inlineLast.target.bound.eval 3 0 == 7 * factor &&
      inlineLast.source.frames == depth && inlineLast.target.frames == 0)
  requireCheck "shared chain runs out of tiny fuel"
    (directLast.target.code.run 3 0 2 == none && inlineLast.target.code.run 3 0 2 == none)

private def testOpacity : IO Unit := do
  let source := "
    fn opaque(n) steps at_most 1 { inc; }
    fn caller(n) steps infer { call opaque; }
    fn callerAgain(n) steps infer { call caller; }
  "
  let entries ← checked source
  requireCheck "bounds remain opaque even when tight" (entries.all (fun entry => !entry.precise))
  requireCheck "each call adds one to the exported bound"
    (entries.map (fun entry => entry.bound.eval 7 0) == [1, 2, 3])
  expectError "exact contract cannot use an opaque summary"
    ((parse (source ++ "fn bad(n) steps exact 4 { call callerAgain; }")).bind check)
  let padded ← checked "
    fn padded(n) steps at_most 10 { inc; }
    fn usePadded(n) steps infer { call padded; }
  "
  let some caller := padded[1]? | throw (IO.userError "missing padded caller")
  requireCheck "caller uses advertised bound" (caller.bound.eval 0 0 == 11)
  requireCheck "runtime uses actual work" (caller.code.run 0 0 11 == some (1, 9))

private def testRegister : IO Unit := do
  let entries ← checked "
    fn idle(n) steps exact 0 {}
    fn down(n) steps infer { dec; dec; }
  "
  let [idle, down] := entries | throw (IO.userError "missing register test entries")
  requireCheck "empty body runs with zero fuel" (idle.code.run 0 6 0 == some (6, 0))
  requireCheck "decrement saturates at zero" (down.code.run 0 1 2 == some (0, 0))
  requireCheck "decrement at zero still needs fuel" (down.code.run 0 0 1 == none)

private def testConditionalCosts : IO Unit := do
  let entries ← checked "
    fn branch(n) steps exact ifzero(2, 1) {
      ifzero { inc; } else {}
    }
    fn bounded(n) steps at_most ifzero(5, 4) frames 0 {
      ifzero { inc; } else {}
    }
    fn afterInc(n) steps exact 2 {
      inc;
      ifzero { inc; inc; } else {}
    }
    fn afterDec(n) steps infer {
      dec;
      ifzero { inc; inc; } else {}
    }
    fn changingLoop(n) steps infer {
      repeat n { ifzero { inc; } else {} }
    }
  "
  let [branch, bounded, afterInc, afterDec, changingLoop] := entries
    | throw (IO.userError "missing conditional test entries")
  requireCheck "exact case costs depend on entry register"
    (branch.precise && branch.bound.eval 0 0 == 2 && branch.bound.eval 0 2 == 1 &&
      branch.code.run 0 0 2 == some (1, 0) && branch.code.run 0 2 1 == some (2, 0))
  requireCheck "conditional upper bounds stay opaque"
    (!bounded.precise && bounded.bound.eval 0 0 == 5 && bounded.bound.eval 0 2 == 4)
  requireCheck "conditional branches use current register after increment"
    (afterInc.precise && afterInc.code.run 0 0 2 == some (1, 0))
  requireCheck "decrement from positive can reach either branch"
    (!afterDec.precise && afterDec.bound.eval 0 1 == 4 &&
      afterDec.code.run 0 1 4 == some (2, 0) && afterDec.code.run 0 2 4 == some (1, 2))
  requireCheck "loop bound accounts for changing branch costs"
    (!changingLoop.precise && changingLoop.bound.eval 3 0 == 10 &&
      changingLoop.bound.eval 3 1 == 7 && changingLoop.code.work 3 0 == 8 && changingLoop.code.work 3 1 == 7 &&
      changingLoop.code.run 3 0 10 == some (1, 2) && changingLoop.code.run 3 1 10 == some (1, 3))
  expectError "scalar exact cannot erase entry-dependent work"
    ((parse "fn bad(n) steps exact 2 { ifzero { inc; } else {} }").bind check)
  expectError "case budget must cover the matching branch"
    ((parse "fn bad(n) steps at_most ifzero(1, 5) { ifzero { inc; } else {} }").bind check)
  expectError "decrement from a positive register does not establish positivity"
    ((parse "fn bad(n) steps exact ifzero(4, 2) { dec; ifzero { inc; inc; } else {} }").bind check)

private def testFrames : IO Unit := do
  let entries ← checked "
    fn step(n) steps exact 1 frames 4 { inc; }
    fn siblings(n) steps infer frames 5 { call step; call step; }
    fn nested(n) steps infer { call siblings; }
    fn guarded(n) steps infer { ifzero {} else { call step; } }
    fn loop(n) steps infer { repeat n { call step; } }
  "
  let [step, siblings, nested, guarded, loop] := entries
    | throw (IO.userError "missing frame test entries")
  requireCheck "callers use advertised frame bound"
    (step.frames == 4 && siblings.frames == 5 && nested.frames == 6)
  requireCheck "sibling calls reuse one frame"
    (siblings.code.runStack 0 1 0 4 == some (2, 0))
  requireCheck "nested calls need overlapping frames"
    (nested.code.runStack 0 1 0 5 == none && nested.code.runStack 0 2 0 5 == some (2, 0))
  requireCheck "only the selected branch consumes frames"
    (guarded.code.runStack 0 0 0 1 == some (0, 0) &&
      guarded.code.runStack 0 0 1 3 == none && guarded.code.runStack 0 1 1 3 == some (2, 0))
  requireCheck "zero iterations skip body frames"
    (loop.code.runStack 0 0 0 1 == some (0, 0) &&
      loop.code.runStack 1 0 0 4 == none && loop.code.runStack 2 1 0 7 == some (2, 0))
  expectError "caller cannot substitute actual depth for advertised frames"
    ((parse "
      fn padded(n) steps exact 1 frames 4 { inc; }
      fn bad(n) steps infer frames 1 { call padded; }
    ").bind check)
  expectError "malformed frames clause" (parse "fn bad(n) steps infer frames { inc; }")

private def testReceipts : IO Unit := do
  let entries ← checked "
    fn settle(n) steps infer frames 0 spent ifzero(2, 4) {
      dec;
      ifzero {} else { inc; inc; }
    }
    fn forward(n) steps infer { call settle; }
    fn hidden(n) steps at_most 5 { call settle; }
    fn ambiguous(n) steps infer { ifzero { inc; } else {} }
  "
  let [settle, forward, hidden, ambiguous] := entries
    | throw (IO.userError "missing receipt test entries")
  let some receipt := settle.receipt | throw (IO.userError "missing asserted receipt")
  let some forwarded := forward.receipt | throw (IO.userError "missing inferred call receipt")
  requireCheck "entry budget covers both initial register classes"
    (!settle.precise && settle.bound.eval 0 0 == 2 && settle.bound.eval 0 2 == 4)
  requireCheck "receipt distinguishes final register classes"
    (receipt.cost.eval 0 0 == 2 && receipt.cost.eval 0 1 == 4)
  requireCheck "same final zero register has the same charge for different inputs"
    (settle.code.runStack 0 0 0 4 == some (0, 2) &&
      settle.code.runStack 0 0 1 4 == some (0, 2) &&
      settle.code.runStack 0 0 2 4 == some (3, 0))
  requireCheck "call receipt includes the call tick"
    (forwarded.cost.eval 0 0 == 3 && forwarded.cost.eval 0 1 == 5 &&
      forward.code.runStack 0 1 1 5 == some (0, 2) &&
      forward.code.runStack 0 1 2 5 == some (3, 0))
  requireCheck "explicit at_most erases a valid receipt" hidden.receipt.isNone
  requireCheck "unequal charges with the same output class have no receipt" ambiguous.receipt.isNone
  let copiedHeader := s!"fn copied(n) steps at_most {settle.bound.pretty} frames {settle.frames} spent {receipt.cost.pretty}"
  let copied ← checked (copiedHeader ++ " { dec; ifzero {} else { inc; inc; } }")
  let [copiedEntry] := copied | throw (IO.userError "missing copied receipt declaration")
  let some copiedReceipt := copiedEntry.receipt
    | throw (IO.userError "missing receipt on copied at_most declaration")
  requireCheck "printed budget and receipt round-trip through an explicit at_most"
    (!copiedEntry.precise && copiedEntry.bound.eval 0 1 == 4 &&
      copiedReceipt.cost.eval 0 0 == 2 && copiedReceipt.cost.eval 0 1 == 4)
  let invalid ← fromExcept (parse "
    fn bad(n) steps infer spent ifzero(2, 3) {
      dec;
      ifzero {} else { inc; inc; }
    }
  ")
  expectError "incorrect charge in a spent assertion" (check invalid)
  let insufficient ← fromExcept (parse "
    fn bad(n) steps infer spent ifzero(0, 2) {
      ifzero { inc; } else {}
    }
  ")
  expectError "spent assertion cannot certify an ambiguous final class" (check insufficient)

private def testReceiptReuse : IO Unit := do
  let settleDecl := "
    fn settle(n) steps infer frames 0 spent ifzero(2, 4) {
      dec;
      ifzero {} else { inc; inc; }
    }
  "
  let declarations ← fromExcept (parse (settleDecl ++ "
    fn balance(n) steps exact 6 frames 1 {
      call settle;
      ifzero { inc; inc; } else {}
    }
  "))
  let direct ← fromExcept (Sharing.checkAndLower Backend.direct declarations)
  let inline ← fromExcept
    (Sharing.checkAndLower { Backend.direct with inlineCalls := true } declarations)
  let [_, directBalance] := direct | throw (IO.userError "missing direct balance entry")
  let [_, inlineBalance] := inline | throw (IO.userError "missing inline balance entry")
  let src := directBalance.source
  let directTarget := directBalance.target
  let inlineTarget := inlineBalance.target
  requireCheck "source exact cost uses the returned fuel"
    (src.precise && src.bound.eval 0 1 == 6 && src.bound.eval 0 2 == 6 && src.frames == 1)
  requireCheck "direct pricing preserves the exact bill and frame"
    (directTarget.precise && directTarget.bound.eval 0 1 == 6 &&
      directTarget.bound.eval 0 2 == 6 && directTarget.frames == 1)
  requireCheck "inline pricing removes one tick and one frame"
    (inlineTarget.precise && inlineTarget.bound.eval 0 1 == 5 &&
      inlineTarget.bound.eval 0 2 == 5 && inlineTarget.frames == 0)
  requireCheck "both paths use exactly six credits with a call"
    (directTarget.code.runStack 0 1 1 6 == some (2, 0) &&
      directTarget.code.runStack 0 1 2 6 == some (3, 0) &&
      directTarget.code.runStack 0 1 1 5 == none)
  requireCheck "both paths use exactly five credits after inlining"
    (inlineTarget.code.runStack 0 0 1 5 == some (2, 0) &&
      inlineTarget.code.runStack 0 0 2 5 == some (3, 0) &&
      inlineTarget.code.runStack 0 0 1 4 == none)
  let asymmetric ← fromExcept (parse (settleDecl ++ "
    fn bad(n) steps exact 6 frames 1 {
      call settle;
      ifzero { inc; } else {}
    }
  "))
  expectError "unbalanced receipts cannot justify the same exact bill" (check asymmetric)
  let unequal ← fromExcept (parse (settleDecl ++ "
    fn unequal(n) steps infer {
      call settle;
      ifzero { inc; } else {}
    }
  "))
  let [_, u] ← fromExcept (check unequal) | throw (IO.userError "missing unequal caller")
  requireCheck "correlated receipt keeps both unequal totals and the tighter zero case"
    (!u.precise && u.bound.eval 0 0 == 5 && u.bound.eval 0 1 == 6 &&
      u.code.work 0 1 == 5 && u.code.work 0 2 == 6)
  let _ ← fromExcept (certify u.toSummary (.atMost (.lit 6)))
  expectError "a reachable positive result still needs six" (certify u.toSummary (.atMost (.lit 5)))
  let price ← fromExcept (Sharing.search [("direct", Backend.direct)] unequal "unequal"
    (.atMost (.lit 6)) (some 1))
  requireCheck "direct pricing uses the correlated upper bound" (price.mode == "direct")

private def testRejections : IO Unit := do
  expectError "unknown call"
    ((parse "fn bad(n) steps infer { call missing; }").bind check)
  expectError "forward call"
    ((parse "fn first(n) steps infer { call later; } fn later(n) steps infer {}").bind check)
  expectError "duplicate name"
    ((parse "fn same(n) steps infer {} fn same(n) steps infer {}").bind check)
  expectError "incorrect exact contract"
    ((parse "fn bad(n) steps exact 2 { inc; }").bind check)
  expectError "upper bound too small"
    ((parse "fn bad(n) steps at_most 1 { inc; inc; }").bind check)

def run : IO Unit := do
  testRejections
  testNested
  testInferredContract
  testCoefficientComparison
  testCallChain
  testOpacity
  testRegister
  testConditionalCosts
  testFrames
  testReceipts
  testReceiptReuse

end TestSuite.Registers
