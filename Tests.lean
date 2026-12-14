import V
import V.Buffer
import Workloads
import Workloads.Ownership
import Workloads.Linear
import Workloads.Flow
import Workloads.Hints
import Workloads.Bounded
import Workloads.Indexed
import Workloads.Descent
import Workloads.Ascent
import Workloads.Heap
import Workloads.Spare
import Workloads.ReportCheck

open V

private def requireCheck (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError s!"test failed: {label}")

private def expectError {α : Type} (label : String) (result : Except String α) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"expected error: {label}")

private def expectErrorContaining {α : Type} (label detail : String)
    (result : Except String α) : IO Unit :=
  match result with
  | .error actual =>
    unless actual.contains detail do
      throw (IO.userError s!"{label}: expected error containing '{detail}', got '{actual}'")
  | .ok _ => throw (IO.userError s!"expected error: {label}")

private def fromExcept {α : Type} (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

private def checked (source : String) : IO (List Entry) :=
  fromExcept ((parse source).bind check)

private def testNested : IO Unit := do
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

private def poolSource (steps cells slots frames : Nat) (body : String) : String :=
  s!"pool steps {steps} cells {cells} slots {slots} frames {frames} " ++ "{" ++ body ++ "}"

private def preparePool (source : String) : IO (List Entry × Pool) := do
  let (decls, pool) ← fromExcept (parsePool source)
  let entries ← fromExcept (check decls)
  return (entries, pool)

private def expectPoolError (label source : String) : IO Unit := do
  let (entries, pool) ← preparePool source
  expectError label (Pool.check entries pool)

private def testQueueOps : IO Unit := do
  let first := (Queue.empty.push 41).push 72
  requireCheck "empty queue has no pop" Queue.empty.pop.isNone
  requireCheck "enqueues store credits on the back stack"
    (first.items == [41, 72] && first.size == 2 && first.potential == 4)
  let some (head, tail) := first.pop | throw (IO.userError "missing first FIFO pop")
  let later := tail.push 99
  let some (next, last) := later.pop | throw (IO.userError "missing second FIFO pop")
  let some (final, emptyAgain) := last.pop | throw (IO.userError "missing third FIFO pop")
  requireCheck "pops preserve FIFO order through both stacks"
    ([head, next, final] == [41, 72, 99] && emptyAgain.size == 0)
  requireCheck "only empty-front pops pay the transfer cost"
    (first.popWork == 5 && tail.potential == 0 && later.popWork == 1 &&
      last.popWork == 3 && emptyAgain.potential == 0)

private def testPoolQueues : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 20 3 0 0 "
    draw 20;
    queue q;
    push q 41;
    push q 72;
    move q r;
    pop r;
    push r 99;
    pop r;
    pop r;
    drop r;
  ")
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "pool computes the exact queue budget and peak cell use"
    (summary.contains "work<=15" && summary.contains "free>=5" && summary.contains "cells=3")
  let log ← fromExcept (Pool.trace entries pool)
  let [first, second, third] := log.filter (·.contains "pop r ->")
    | throw (IO.userError "expected three pops from the moved queue")
  requireCheck "pool traces FIFO values in order through both stacks"
    (first.contains "pop r -> 41" && second.contains "pop r -> 72" && third.contains "pop r -> 99")
  requireCheck "queue trace accounts for the two reversals"
    (log.getLast?.any (·.contains "total host=0 free=5 work=15 burned=0"))
  let (entries, pool) ← preparePool (poolSource 10 2 0 0 "
    draw 10;
    queue q;
    push q 41;
    drop q;
    queue r;
    push r 72;
    drop r;
  ")
  let _ ← fromExcept (Pool.check entries pool)
  let queueProgram := poolSource 20 4 0 0
  for (label, body) in [
    ("moved-from queue handle", "queue q; move q r; push q 1; drop r;"),
    ("move cannot overwrite a queue", "queue q; queue r; move q r; drop r;"),
    ("move requires a distinct destination", "queue q; move q q; drop q;"),
    ("queue handle cannot be created twice", "queue q; queue q; drop q;"),
    ("queue handle cannot be dropped twice", "queue q; drop q; drop q;"),
    ("empty queue cannot be popped", "queue q; pop q; drop q;"),
    ("open queue handle at pool exit", "queue q;")
  ] do
    expectPoolError label (queueProgram ("draw 20; " ++ body))
  expectPoolError "a queue root uses one cell"
    (poolSource 5 0 0 0 "draw 5; queue q; drop q;")
  expectPoolError "queued entries use cells in addition to the root"
    (poolSource 5 1 0 0 "draw 5; queue q; push q 1; drop q;")
  expectPoolError "drop needs liquid before releasing stored queue credits"
    (poolSource 5 2 0 0 "draw 5; queue q; push q 1; drop q;")

private def testPoolCredits : IO Unit := do
  let (entries, pool) ← preparePool (poolSource 5 0 0 0 "
    draw 4; release 3; draw 4; burn 5;
  ")
  let _ ← fromExcept (Pool.check entries pool)
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "host transfers consume no work and burns are recorded separately"
    (log.getLast?.any (·.contains "total host=0 free=0 work=0 burned=5"))
  for (label, body) in [
    ("draw cannot exceed host credits", "draw 6;"),
    ("burn cannot spend the host's undrawn credits", "burn 1;"),
    ("release cannot exceed liquid", "draw 3; release 4;"),
    ("burn cannot spend more liquid than drawn", "draw 3; burn 4;"),
    ("burn does not replenish the host", "draw 5; burn 5; draw 1;")
  ] do
    expectPoolError label (poolSource 5 0 0 0 body)

private def testBufferMuladd : IO Unit := do
  let maxWord := radix - 1
  let cases : List (List Nat × Nat × Nat) := [
    ([], 0, 0),
    ([], maxWord, maxWord),
    ([3], 10, 4),
    ([7, 11, 5], 12345, 67890),
    ([12, 0, 0], 0, 0),
    ([maxWord, maxWord], maxWord, maxWord),
    ([maxWord, maxWord, maxWord], maxWord, maxWord)
  ]
  let word := fun n =>
    match Word.ofNat? n with
    | some value => pure value
    | none => throw (IO.userError s!"test case is not a word: {n}")
  for (digits, factor, addend) in cases do
    let mut buffer := Buffer.empty
    for digit in digits do
      buffer := (buffer.push (← word digit)).after
    let original := digits.foldr (fun digit rest => digit + radix * rest) 0
    let result := buffer.muladd (← word factor) (← word addend)
    let expected := original * factor + addend
    let carry := expected / radix ^ digits.length
    let appended := if carry == 0 then 0 else 1
    let grew := appended == 1 && buffer.capacity == digits.length
    requireCheck s!"muladd on {digits} matches natural-number arithmetic"
      (result.after.toNat == expected && result.after.data.size == digits.length + appended)
    requireCheck s!"muladd on {digits} charges any appended word and resize separately"
      (result.work == 1 + digits.length + appended + (if grew then 1 + digits.length else 0) &&
        result.scratch == (if grew then buffer.capacity else 0))

private def testPoolArrays : IO Unit := do
  let resizing := "
    draw 30;
    queue q;
    push q 17;
    array a;
    push a 7;
    push a 8;
    push a 9;
    read a 0;
    write a 0 42;
    move a b;
    pop b;
    read b 0;
    pop b;
    pop b;
    drop b;
    drop q;
  "
  let (entries, pool) ← preparePool (poolSource 30 9 0 0 resizing)
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "array resize includes old and new buffers beside other live assets"
    (summary.contains "work<=22" && summary.contains "free>=8" && summary.contains "cells=9")
  let (_, small) ← preparePool (poolSource 30 8 0 0 resizing)
  expectErrorContaining "a final footprint that fits does not admit the resize peak"
    "need 9 cells, capacity 8 (7 after + 2 temporary)" (Pool.check entries small)
  let log ← fromExcept (Pool.trace entries pool)
  let [last, next, first] := log.filter (·.contains "pop b ->")
    | throw (IO.userError "expected three pops from the moved array")
  requireCheck "moving an array preserves indexed writes and LIFO order"
    (last.startsWith "pop b -> 9 " && next.startsWith "pop b -> 8 " &&
      first.startsWith "pop b -> 42 " && log.any (·.contains "read b 0 -> 42 "))
  requireCheck "array trace matches the static work with no task dispatches"
    (log.getLast?.any (·.contains "total host=0 free=8 work=22 burned=0"))
  let retained := "array a; push a 1; push a 2; pop a; pop a; "
  let (entries, pool) ← preparePool (poolSource 10 4 0 0
    ("draw 10; " ++ retained ++ "push a 9; drop a;"))
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "push reuses capacity after popping all words"
    (summary.contains "work<=10" && summary.contains "free>=0" && summary.contains "cells=4")
  expectPoolError "empty array still owns its allocated capacity"
    (poolSource 30 4 0 0 ("draw 30; " ++ retained ++ "queue q; push q 1; drop q; drop a;"))
  let (entries, pool) ← preparePool (poolSource 30 4 0 0
    ("draw 30; " ++ retained ++ "drop a; queue q; push q 1; drop q;"))
  let _ ← fromExcept (Pool.check entries pool)
  expectPoolError "an array header needs a cell"
    (poolSource 2 0 0 0 "draw 2; array a; drop a;")
  expectPoolError "a growing push must pay the copy and resize"
    (poolSource 5 4 0 0 "draw 5; array a; push a 1; push a 2; drop a;")
  for (label, body) in [
    ("uninitialized array index", "array a; read a 0; drop a;"),
    ("retained capacity is outside the read bounds",
      "array a; push a 0; pop a; read a 0; drop a;"),
    ("retained capacity is outside the write bounds",
      "array a; push a 0; pop a; write a 0 1; drop a;"),
    ("an empty array cannot be popped", "array a; pop a; drop a;"),
    ("moved-from array handle", "array a; move a b; push a 0; drop b;"),
    ("move cannot alias two array handles", "array a; array b; move a b; drop b;"),
    ("array handles cannot alias queues", "queue q; array q; drop q;"),
    ("index operations require an array", "queue q; push q 0; read q 0; drop q;"),
    ("muladd requires an array", "queue q; muladd q 1 0; drop q;"),
    ("an array must be dropped before exit", "array a;")
  ] do
    expectPoolError label (poolSource 30 8 0 0 ("draw 30; " ++ body))
  for (label, body) in [
    ("array push rejects a 33-bit word", "push a 4294967296;"),
    ("array write rejects a 33-bit word", "push a 0; write a 0 4294967296;"),
    ("muladd rejects a 33-bit factor", "muladd a 4294967296 0;"),
    ("muladd rejects a 33-bit addend", "muladd a 0 4294967296;")
  ] do
    expectPoolError label (poolSource 30 8 0 0 ("draw 30; array a; " ++ body ++ "drop a;"))
  let (entries, pool) ← preparePool (poolSource 6 2 0 0
    "draw 6; queue q; push q 4294967296; pop q; drop q;")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "the array word limit does not apply to queues"
    (log.any (·.contains "pop q -> 4294967296"))

private def testPoolMuladd : IO Unit := do
  let carry := "array a; push a 4294967295; push a 4294967295; muladd a 4294967295 4294967295; "
  let (entries, pool) ← preparePool (poolSource 24 7 0 0 ("draw 24; " ++ carry ++
    "read a 0; read a 1; read a 2; muladd a 0 0; pop a; pop a; pop a; drop a;"))
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "muladd charges word work and a carry append, then reuses storage without a carry"
    (summary.contains "work<=24" && summary.contains "free>=0" && summary.contains "cells=7")
  let log ← fromExcept (Pool.trace entries pool)
  let [low, middle, high] := log.filter (·.contains "read a")
    | throw (IO.userError "expected three reads after maximum carry")
  requireCheck "maximum carry propagates through existing words and appends a new word"
    (low.contains "-> 0" && middle.contains "-> 0" && high.contains "-> 4294967295")
  let pops := log.filter (·.contains "pop a ->")
  requireCheck "muladd preserves length when its high words become zero"
    (pops.length == 3 && pops.all (·.startsWith "pop a -> 0 "))
  let (_, small) ← preparePool (poolSource 24 6 0 0 ("draw 24; " ++ carry ++ "drop a;"))
  expectErrorContaining "muladd carry growth needs both buffers live"
    "need 7 cells, capacity 6 (5 after + 2 temporary)" (Pool.check entries small)
  let (_, short) ← preparePool (poolSource 12 7 0 0 ("draw 12; " ++ carry ++ "drop a;"))
  expectErrorContaining "muladd carry append must pay its push and resize work"
    "need 7 free steps, only 6 guaranteed" (Pool.check entries short)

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

private def testPoolJobs : IO Unit := do
  let worker := "fn worker(n) steps at_most ifzero(7, 4) frames 1 {
    ifzero { inc; } else {}
  } "
  let budgetedJob := "draw 8; spawn j worker(3, 4); grant j 5; dispatch j;"
  let (entries, pool) ← preparePool (worker ++ poolSource 8 0 1 1 budgetedJob)
  let summary ← fromExcept (Pool.check entries pool)
  requireCheck "static job summary reserves the advertised fuel and frames"
    (summary.contains "work<=7" && summary.contains "free>=1" &&
      summary.contains "slots=1" && summary.contains "frames=1")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "job dispatch uses the supplied initial register"
    (log.any (·.contains "dispatch j -> 4"))
  requireCheck "runtime job accounting returns all unspent private fuel"
    (log.getLast?.any (·.contains "total host=0 free=4 work=4 burned=0"))
  expectPoolError "static accounting cannot spend the runtime-only refund"
    (worker ++ poolSource 8 0 1 1 (budgetedJob ++ "burn 2;"))
  let (entries, pool) ← preparePool (worker ++ poolSource 20 0 1 1 "
    draw 20;
    spawn first worker(3, 4);
    grant first 5;
    cancel first;
    spawn second worker(3, 4);
    grant second 4;
    dispatch second;
    spawn third worker(3, 4);
    grant third 4;
    dispatch third;
    burn 3;
  ")
  let _ ← fromExcept (Pool.check entries pool)
  expectPoolError "dispatch needs the advertised frames"
    (worker ++ poolSource 8 0 1 0 budgetedJob)
  expectPoolError "spawning requires a job slot"
    (worker ++ poolSource 8 0 0 1 budgetedJob)
  expectPoolError "dispatch has an overhead tick in liquid credits"
    (worker ++ poolSource 7 0 1 1 "draw 7; spawn j worker(3, 4); grant j 5; dispatch j;")
  let jobProgram := fun body : String => worker ++ poolSource 20 0 2 1 ("draw 20; " ++ body)
  for (label, body) in [
    ("spawn requires a checked entry point", "spawn j missing(0, 0); cancel j;"),
    ("job grant must pay its overhead", "spawn j worker(0, 4); grant j 19; cancel j;"),
    ("dispatch cannot use the pool's liquid credits", "spawn j worker(0, 4); dispatch j;"),
    ("dispatch enforces the budget for the starting register",
      "spawn j worker(3, 0); grant j 5; dispatch j;"),
    ("dispatch cannot use another job's grant",
      "spawn j worker(0, 4); spawn k worker(0, 4); grant j 5; dispatch k; cancel j;"),
    ("job handle cannot be spawned twice", "spawn j worker(0, 4); spawn j worker(0, 4); cancel j;"),
    ("a cancelled job handle cannot be used", "spawn j worker(0, 4); cancel j; grant j 1;"),
    ("a moved job handle cannot still be dispatched",
      "spawn j worker(0, 4); grant j 4; move j k; dispatch j; cancel k;"),
    ("a dispatched job handle cannot be reused",
      "spawn j worker(0, 4); grant j 4; dispatch j; dispatch j;"),
    ("open job handle at pool exit", "spawn j worker(0, 4);")
  ] do
    expectPoolError label (jobProgram body)
  let loopWorker := "fn loop(n) steps exact 1 + 2*n { repeat n { inc; } } "
  let (entries, pool) ← preparePool (loopWorker ++ poolSource 11 0 1 0
    "draw 11; spawn j loop(3, 4); grant j 7; move j k; dispatch k;")
  let log ← fromExcept (Pool.trace entries pool)
  requireCheck "moving a job preserves its arguments and private credits"
    (log.any (·.contains "dispatch k -> 7") &&
      log.getLast?.any (·.contains "total host=0 free=0 work=11 burned=0"))
  expectPoolError "dispatch evaluates the polynomial budget at its supplied n"
    (loopWorker ++ poolSource 10 0 1 0 "draw 10; spawn j loop(3, 4); grant j 6; dispatch j;")
  let (invalidDecls, emptyPool) ← fromExcept (parsePool
    ("fn bad(n) steps exact 2 { inc; } " ++ poolSource 0 0 0 0 ""))
  expectError "source contracts are checked even before an empty pool"
    ((check invalidDecls).bind fun entries => Pool.check entries emptyPool)

private def terminalSource (steps frames : Nat) (body : String) : String :=
  s!"terminal smoke steps {steps} frames {frames} " ++ "{" ++ body ++ "}"

private def prepareTerminal (source : String) : IO (Σ t : Terminal, Terminal.Ready t) := do
  let (decls, terminal) ← fromExcept (parseTerminal source)
  let entries ← fromExcept (check decls)
  let ready ← fromExcept (Terminal.compile entries terminal)
  return ⟨terminal, ready⟩

private def expectTerminalError (label detail source : String) : IO Unit := do
  let (decls, terminal) ← fromExcept (parseTerminal source)
  let entries ← fromExcept (check decls)
  expectErrorContaining label detail (Terminal.compile entries terminal)

private def testTerminalValidation : IO Unit := do
  for (label, detail, body) in [
    ("state names are unique", "duplicate state field", "state x = 0; state x = 1; start {} on go {}"),
    ("commands are unique", "duplicate command", "start {} on go {} on go x {}"),
    ("quit is reserved", "'quit' is reserved", "start {} on quit {}"),
    ("parameters cannot shadow fields", "'x' shadows a state field", "state x = 0; start {} on go x {}"),
    ("parameters cannot be assigned", "unknown state field 'x'", "start {} on go x { set x = 1; }"),
    ("parameters are local to the handler", "unknown state field 'x'",
      "start {} on first x {} on next { show \"x=\" x; }"),
    ("unknown functions are rejected", "unknown function 'missing'",
      "state x = 0; start {} on go { call missing(0, x) into x; }")
  ] do
    expectTerminalError label detail (terminalSource 50 2 body)
  expectTerminalError "dead branches still contribute to the step limit" "on go needs 4 steps, limit 3"
    (terminalSource 3 0 "start {} on go { if 0 == 1 { say \"unreachable\"; } }")
  expectTerminalError "dead branches still contribute to the frame limit" "on go needs 1 frame, limit 0"
    ("fn step(n) steps exact 1 { inc; } " ++ terminalSource 50 0
      "state x = 0; start {} on go { if 0 == 1 { call step(0, x) into x; } }")
  for (label, detail, body) in [
    ("start is required", "expected 'start'", "on go {}"),
    ("at least one handler is required", "expected 'on'", "start {}"),
    ("ceiling must be a literal", "a natural number literal for the upper bound",
      "start {} on go x { repeat min(x, x) {} }"),
    ("capped expression is allowed only as a size", "expected ';'",
      "state x = 0; start {} on go { set x = min(x, 2); }"),
    ("comparison must be contiguous", "expected a natural number, variable name, or '('",
      "start {} on go { if 0 < = 1 {} }"),
    ("strings cannot span lines", "control character in string literal",
      "start { say \"line\nline\"; } on go {}")
  ] do
    expectErrorContaining label detail (parseTerminal (terminalSource 50 2 body))
  expectErrorContaining "terminal must be last" "expected end of input"
    (parseFile (terminalSource 50 2 "start {} on go {}" ++ " fn step(n) steps infer {}"))

private def testTerminalTurns : IO Unit := do
  let ⟨_, ready⟩ ← prepareTerminal (terminalSource 100 0 "
    state left = 3;
    start { say \"ready\"; }
    on sample { repeat min(left, 5) { set left = left - 1; } show \"left=\" left; }
    on halt {
      repeat 3 { repeat 3 { if 0 == 0 { say \"stop\"; stop; } say \"inner\"; } say \"outer\"; }
      say \"after\";
    }
  ")
  let start := Terminal.startSession ready
  requireCheck "startup output and work" (start.lines == ["ready"] && start.work == 1)
  expectErrorContaining "unknown event is rejected" "unknown command 'oops'"
    (Terminal.respond ready start "oops")
  expectErrorContaining "event without a parameter rejects extras" "usage: sample"
    (Terminal.respond ready start "sample 1")
  let sampled ← fromExcept (Terminal.respond ready start "sample")
  requireCheck "repeat samples the changing count once"
    (sampled.lines == ["left=0"] && sampled.work == 21 && sampled.frames == 0)
  let zero ← fromExcept (Terminal.respond ready sampled "sample")
  requireCheck "repeat with zero still charges count evaluation and setup"
    (zero.lines == ["left=0"] && zero.work == 6)
  let stopped ← fromExcept (Terminal.respond ready zero "halt")
  requireCheck "nested stop skips later iterations and commands"
    (stopped.stopped && stopped.lines == ["stop"] && stopped.work == 9 && stopped.frames == 0)
  expectErrorContaining "a stopped session cannot respond again" "session has ended"
    (Terminal.respond ready stopped "sample")

private def testTerminalCallAccounting : IO Unit := do
  let worker := "
    fn worker(n) steps at_most ifzero(12, 8) {
      ifzero { inc; inc; } else { dec; }
    }
  "
  let body := "
    state x = 0;
    start {}
    on go { call worker(0, x) into x; show \"x=\" x; }
  "
  expectTerminalError "call reserves the larger entry case" "on go needs 16 steps, limit 15"
    (worker ++ terminalSource 15 1 body)
  let ⟨_, ready⟩ ← prepareTerminal (worker ++ terminalSource 16 1 body)
  let fromZero ← fromExcept (Terminal.respond ready (Terminal.startSession ready) "go")
  requireCheck "zero entry spends actual opaque callee work and retains slack"
    (fromZero.lines == ["x=2"] && fromZero.work == 7 && fromZero.frames == 1)
  let fromPositive ← fromExcept (Terminal.respond ready fromZero "go")
  requireCheck "positive entry spends actual opaque callee work and retains slack"
    (fromPositive.lines == ["x=1"] && fromPositive.work == 6 && fromPositive.frames == 1)

private def testPoolSpawnFromErrors : IO Unit := do
  let worker := "fn step(n) steps exact 1 { inc; } "
  for (label, detail, steps, body) in [
    ("spawn from empty queue", "queue 'q' is empty", 20, "draw 20; queue q; spawn j step(0, pop q);"),
    ("spawn from stale name", "no live handle 'q'", 20,
      "draw 20; queue q; push q 3; move q r; spawn j step(0, pop q);"),
    ("queue operand cannot be a job", "'q' is not a queue", 20,
      "draw 20; spawn q step(0, 3); spawn j step(0, pop q);"),
    ("spawn cannot reuse its queue's handle", "handle 'q' is already live", 20,
      "draw 20; queue q; push q 3; spawn q step(0, pop q);"),
    ("spawn cannot overwrite another handle", "handle 'j' is already live", 20,
      "draw 20; queue q; push q 3; queue j; spawn j step(0, pop q);"),
    ("spawn from queue needs liquid credit", "need 2 free steps, only 1 guaranteed", 5,
      "draw 5; queue q; push q 3; spawn j step(0, pop q);"),
    ("spawned job starts without private credit", "job 'j' needs 1 private steps, granted 0", 20,
      "draw 20; queue q; push q 3; spawn j step(0, pop q); dispatch j;")
  ] do
    let (entries, pool) ← preparePool (worker ++ poolSource steps 4 2 0 body)
    expectErrorContaining label detail (Pool.check entries pool)
  expectErrorContaining "spawn pop requires a queue name" "expected a source queue name"
    (parsePool (poolSource 20 4 2 0 "spawn j step(0, pop);"))

private def testWordComparisons : IO Unit := do
  let (_, pool) ← preparePool (poolSource 0 0 0 0 "
    fn compareWords(mut array buf, word x, word y) returns word steps infer {
      return select(x + 1 < y * 2,
        select(x != y, (x >= y) + 10*(x <= y), 99),
        (x == y) + 2*(x > y));
    }
    fn eager(mut array buf) returns word steps infer { return select(2, 7, 1 + 2*3); }
  ")
  let table ← fromExcept (Borrow.link pool)
  for (x, y, expected) in [
      (0, 1, 10), (0, 0, 1), (2, 1, 2), (radix - 1, 1, 1), (radix - 1, radix - 1, 99)] do
    let ⟨f, args⟩ ← fromExcept (Borrow.resolve table "compareWords" [x, y])
    let out := f.code.run Buffer.empty args 0
    requireCheck s!"word comparisons use unsigned, wrapping operands for {x} and {y}"
      (out.result.word?.map Fin.val == some expected)
  let ⟨f, args⟩ ← fromExcept (Borrow.resolve table "eager" [])
  let out := f.code.run Buffer.empty args 0
  requireCheck "select treats a nonzero condition as true and charges both branches"
    (out.result.word?.map Fin.val == some 7 && out.work == 9 && f.code.bound.eval 0 == 9)
  expectError "word comparisons do not chain without parentheses"
    (parsePool (poolSource 0 0 0 0 "
      fn bad(mut array buf, word x) returns word steps infer { return x < 2 < 3; }"))

private def testPartitionSearch : IO Unit := do
  let (_, .pool pool) ← Library.load "examples/library/search.vlib"
    | throw (IO.userError "expected an array library for search")
  let table ← fromExcept (Borrow.link pool)
  let sizes := [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33]
  let cases := [0, 0, radix / 2 - 1, radix / 2, radix / 2, radix - 1] ::
    sizes.map fun n => (List.range n).map fun i =>
      if i < n / 4 then 0 else if i + 2 ≥ n then radix - 1 else i / 2 + 1
  for words in cases do
    let mut buf := Buffer.empty
    for value in words do
      let some word := Word.ofNat? value | throw (IO.userError "invalid search test word")
      buf := (buf.push word).after
    let n := words.length
    let width := ((List.range (n + 1)).filter (fun k => decide (2 ^ k ≤ n))).length
    let budget := 4 * max 1 width + 6
    for key in [0, 1, 2, n / 2 + 1, radix / 2, radix - 2, radix - 1] do
      let lower := (words.takeWhile (fun word => decide (word < key))).length
      let upper := (words.takeWhile (fun word => decide (word ≤ key))).length
      for (name, expected) in [("bisect_left", lower), ("bisect_right", upper)] do
        let ⟨f, args⟩ ← fromExcept (Borrow.resolve table name [key])
        let out := f.code.run buf args 0
        let label := s!"{name} at length {n} and key {key}"
        requireCheck s!"correct partition index for {label}"
          (out.result.word?.map Fin.val == some expected)
        requireCheck s!"read-only search preserves the owner and its storage for {label}"
          (out.after.data == buf.data && out.after.capacity == buf.capacity && out.scratch == 0)
        requireCheck s!"logarithmic work and zero nested frames for {label}"
          (f.code.bound.eval n == budget && out.work ≤ budget &&
            out.work + out.refund == budget && f.code.depth == 0 && out.peak.val == 0)
        if name == "bisect_left" && key == 0 && (n == 0 || 2 ^ (width - 1) == n) then
          requireCheck s!"empty and power-of-two searches meet the expected endpoint bill for {label}"
            (out.work == (if n == 0 then 6 else budget))

private def testPartitionValidation : IO Unit := do
  for (label, detail, body) in [
      ("search cannot reborrow during a loop", "cannot search while an array element is live",
        "for item in buf { partition x in buf while x < key into pos; }"),
      ("search item cannot shadow a word parameter", "search item 'key' shadows a parameter",
        "partition key in buf while key < 2 into pos;"),
      ("search destination must already exist", "unknown word 'missing'",
        "partition item in buf while item < key into missing;")
  ] do
    let src := "fn bad(mut array buf, word key) returns word steps infer { let pos = 0; " ++
      body ++ "return pos; }"
    let (entries, pool) ← preparePool (poolSource 0 0 0 0 src)
    expectErrorContaining label detail (Pool.check entries pool)
  expectError "partition syntax requires an explicit destination"
    (parsePool (poolSource 0 0 0 0 "
      fn bad(mut array buf, word key) steps infer { partition item in buf while item < key; }"))
  expectPoolError "declared search budget must cover logarithmic and fixed work"
    (poolSource 0 0 0 0 "
      fn bad(mut array buf, word key) returns word steps at_most 4*bits(n) + 5 {
        let pos = 0;
        partition item in buf while item < key into pos;
        return pos;
      }
    ")

private def testLogCostBounds : IO Unit := do
  let base ← fromExcept (parseCostExpr "bits(n)")
  let shifted ← fromExcept (parseCostExpr "bits(n + 1)")
  for n in [0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32] do
    requireCheck s!"shifted bit length is monotone at {n}"
      (base.eval n ≤ shifted.eval n && shifted.eval n == base.eval (n + 1))
  requireCheck "bit length includes a minimum of one and changes at a power of two"
    ([0, 1, 2, 3, 4, 7, 8].map base.eval == [1, 1, 2, 2, 3, 3, 4])
  let product ← fromExcept (parseCostExpr "bits(n + 1)*n*bits(n) + 2*bits(n + 1)")
  let mixed ← fromExcept (parseCostExpr "7 + 3*n + 2*bits(n + 1) + bits(n)*4")
  for price in [base, shifted, mixed, product] do
    for d in [0, 1, 3, 15, 31, 127] do
      for m in [0, 1, 2, 8, 32, 66] do
        let expected := ((List.range m).map fun j => price.eval (d+j)).sum
        requireCheck s!"visit sum for {price.pretty} at {d} over {m} lengths"
          (Borrow.Stream.fastVisits price true d m == expected)
  let reordered ← fromExcept (parseCostExpr "n*bits(n)*bits(n + 1) + bits(n + 1) + bits(n + 1)")
  requireCheck "mixed logarithmic products commute and collect their like factors"
    (product.le reordered && reordered.le product &&
      product.normalize.pretty == reordered.normalize.pretty)
  let lower ← fromExcept (parseCostExpr "n*bits(n) + bits(n + 1)")
  let upper ← fromExcept (parseCostExpr "n*n*bits(n) + bits(n + 1)")
  requireCheck "a shift proves a mixed logarithmic inequality beyond coefficient comparison"
    (!lower.le upper && (lower.verifyCut upper 1).isSome && (lower.proveBound upper).isSome)
  requireCheck "swapping the mixed inequality cannot certify a smaller bound"
    (upper.proveBound lower).isNone

def main : IO Unit := do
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
  testQueueOps
  testPoolQueues
  testBufferMuladd
  testPoolArrays
  testPoolMuladd
  testArrayCallFallback
  testArrayCallEscrow
  testArrayCallEarlyReturn
  testArrayCallPreReserveGuard
  testArrayCallValidation
  testArrayWordArithmetic
  testArrayComposition
  testArrayDelegatedGrowth
  testArrayCompositionValidation
  testArrayScalarResults
  testFirstVisitBounds
  testArrayScalarResultValidation
  testArrayResultDelivery
  testFallibleArrayResults
  testForwardResults
  testArrayShiftedBounds
  testBorrowedLocals
  testStreamIsolation
  testStreamBatchGrowth
  testCursorMerge
  testCursorLocals
  testCursorValidation
  testStreamEntryGuards
  testSequentialStreamGuards
  testGrowthContinuation
  testWordComparisons
  testPartitionSearch
  testPartitionValidation
  testLogCostBounds
  testPoolCredits
  testPoolJobs
  testPoolSpawnFromErrors
  testTerminalValidation
  testTerminalTurns
  testTerminalCallAccounting
  expectError "missing semicolon" (parse "fn bad(n) steps infer { inc }")
  expectError "unbalanced expression" (parse "fn bad(n) steps exact (1 + n {}")
  expectError "trailing input" (parse "fn bad(n) steps infer {} unexpected")
  expectError "missing declaration" (parse "// no functions")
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
  Workloads.run
  Workloads.Ownership.run
  Workloads.testLinear
  Workloads.Flow.run
  Workloads.Hints.run
  Workloads.Bounded.run
  Workloads.Indexed.run
  Workloads.Descent.run
  Workloads.Ascent.run
  Workloads.Heap.run
  Workloads.Spare.run
  Workloads.ReportCheck.run
  IO.print (← IO.Process.run {cmd := "bash", args := #["tests/cli.sh"]})
  IO.println "All V tests passed."
