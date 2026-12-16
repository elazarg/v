import V.ArrayControl
import V.ArrayFrame
import V.IndexChecker
import V.Preallocate

namespace V.Borrow.Indexed

/-- Only the destination and frame can change. The type of the returned
    vector keeps the destination length fixed on every successful exit. -/
structure Edited (n : Nat) (r : Bool) (budget depth : Nat) where
  data : Vector Word n
  result : Result r
  work : Nat
  paid : work ≤ budget
  peak : Fin (depth + 1)

structure Edit (k : Nat) (r : Bool) where
  bound : Cost
  depth : Nat
  run : {n : Nat} → (ctx : Scope bounded [] n) → State k n →
    Edited n r (bound.eval (extent n ctx.base)) depth

namespace Edit

variable {k : Nat} {r : Bool}

def exit (ret : Exit (Vector Word k) r) : Edit k r :=
  ⟨.lit ret.cost, 0, fun _ s =>
    let out := ret.run s.vars
    ⟨s.data, out.val, out.spent, out.paid, 0⟩⟩

def branch (test : Condition (Vector Word k)) (yes no : Edit k r) : Edit k r :=
  ⟨.add (.lit test.cost) (yes.bound.join no.bound), max yes.depth no.depth, fun ctx s =>
    let decision := test.run s.vars
    if decision.val then
      let out := yes.run ctx s
      ⟨out.data, out.result, decision.spent + out.work,
        Nat.add_le_add decision.paid (Nat.le_trans out.paid (Cost.le_join_left ..)),
        out.peak.castLE (Nat.succ_le_succ (Nat.le_max_left ..))⟩
    else
      let out := no.run ctx s
      ⟨out.data, out.result, decision.spent + out.work,
        Nat.add_le_add decision.paid (Nat.le_trans out.paid (Cost.le_join_right ..)),
        out.peak.castLE (Nat.succ_le_succ (Nat.le_max_right ..))⟩⟩

/-- Each scan returns before the continuation runs. Both use the original
    readers and spare capacity. Checked positions stay local to the scan. -/
def before (scan : Scan k) (rest : Edit k r) : Edit k r :=
  ⟨.add scan.cost rest.bound, max scan.depth rest.depth, fun ctx s =>
    let pass := scan.run ctx s
    let out := rest.run ctx pass.state
    ⟨out.data, out.result, pass.work + out.work, Nat.add_le_add (scan.paid ctx s) out.paid,
      maxPeak pass.peak out.peak⟩⟩

private def instruction (fs : Table) (f : ArrayFn) (r : Bool) :
    ArrayStmt → Except String (Edit f.params.length r → Edit f.params.length r)
  | .indexed cursor name divisor ops => do
    let body : RepeatStmt := ops.foldr PathStmt.step .done
    return before (← compileRepeat fs f (.counted cursor name divisor) body)
  | .bounded limit body => do
    return before (← compileRepeat fs f limit body)
  | .atIndex cursor array offset hit miss => do
    return before (← compileGuard fs f cursor offset hit miss array)
  | .call name array args dest => do
    return before (.call (← compileFixedCall fs f name array args dest))
  | .set name expr => do
    let i ← wordIndex f name
    let v ← timedFormula (param f) expr
    let act := Action.assign (scope := Scope bounded []) i v
    return before {
      cost := .lit act.cost, depth := 0
      run ctx s :=
        let edit := act.run ctx s
        ⟨edit.val, edit.spent, 0⟩
      paid ctx s := (act.run ctx s).paid }
  | _ => throw "a fixed edit with readers accepts set, if, if index, repeat, fixed calls and return; use a separate stream for growth"

/-- The public price and the actual admission gate use the same plan as
    other reader loans. No planning or allocation pass is needed here. -/
private def publish (f : ArrayFn) (init : Init f.params.length)
    (edit : Edit init.names.length f.returnsWord) : Except String StreamFn := do
  let ⟨direct⟩ : PLift (f.contract = none) ← match h : f.contract with
    | none => pure ⟨h⟩
    | some _ => throw "a fixed edit cannot be a capped stream alias"
  let estimate := Cost.add (.lit init.frame.cost) edit.bound
  let pub ← Stream.publishPlan f estimate (.uniform estimate) (fun _ _ => Nat.le_refl _)
  let rates := List.replicate f.inputs.length 0
  let run (b : Buffer) (inputs : List Buffer) (args : Vector Word f.params.length) (space : Nat) :
      StreamOut b space (pub.plan.eval b inputs args.toList)
        (Stream.growth none args b.data.size (0 + Stream.bill rates inputs)) edit.depth f.returnsWord :=
    let frame := init.frame.timed args
    let ctx : Scope bounded [] b.data.size := ⟨inputs, fun i => Fin.elim0 i, b.capacity - b.data.size⟩
    let out := edit.run ctx ⟨b.data.toVector, frame.val⟩
    let after : Buffer := ⟨out.data.toArray, b.capacity, by simpa using b.fits⟩
    ⟨.ok out.result, after, frame.spent + out.work, 0,
      Nat.le_trans (Nat.add_le_add frame.paid out.paid) (pub.grant b inputs args.toList),
      by simp [after], by simp [after], out.peak, by simp [Completion.isFull]⟩
  return {
    decl := f, bound := pub.bound, emits := rates, markers := 0, plan := pub.plan, depth := edit.depth
    ceiling := pub.ceiling, run
    fixed := some ⟨direct, fun _ _ _ _ => ⟨rfl, rfl, Vector.size_toArray _, rfl⟩⟩
  }

def compile (fs : Table) (f : ArrayFn) : Except String StreamFn := do
  let init ← prepareLocals f
  let scope := { f with params := init.names }
  let rules : BlockRules _ (Edit init.names.length f.returnsWord) f.returnsWord :=
    ⟨param scope, exit, branch, instruction fs scope f.returnsWord⟩
  let ending := (implicitExit f.returnsWord).map exit
  publish f init (← rules.compile ending f.body)

end Edit
end V.Borrow.Indexed
