import V.ArrayControl
import V.ArrayFrame
import V.IndexChecker
import V.Preallocate

namespace V.Borrow.Indexed

/-- Only the destination and frame can change. The type of the returned
    vector keeps the destination length fixed on every successful exit. -/
structure Edited (n : Nat) (r : Bool) (budget : Nat) where
  data : Vector Word n
  result : Result r
  work : Nat
  paid : work ≤ budget

structure Edit (k : Nat) (r : Bool) where
  bound : Cost
  run : {n : Nat} → (inputs : List Buffer) → State k n → Edited n r (bound.eval (extent n inputs))

namespace Edit

variable {k : Nat} {r : Bool}

def exit (ret : Exit (Vector Word k) r) : Edit k r :=
  ⟨.lit ret.cost, fun _ s => ⟨s.data, ret.read s.vars, ret.cost, Nat.le_refl _⟩⟩

def branch (test : Condition (Vector Word k)) (yes no : Edit k r) : Edit k r :=
  ⟨.add (.lit test.cost) (yes.bound.join no.bound), fun inputs s =>
    if test.holds s.vars then
      let out := yes.run inputs s
      ⟨out.data, out.result, test.cost + out.work,
        Nat.add_le_add_left (Nat.le_trans out.paid (Cost.le_join_left ..)) _⟩
    else
      let out := no.run inputs s
      ⟨out.data, out.result, test.cost + out.work,
        Nat.add_le_add_left (Nat.le_trans out.paid (Cost.le_join_right ..)) _⟩⟩

/-- Reuse the path interpreter for both a single probe and a whole
    traversal. Joining the next statement never extends address scope. -/
def before (price : Cost)
    (step : {n : Nat} → (ctx : Scope bounded [] n) → State k n → State k n × Nat)
    (safe : ∀ {n} (ctx : Scope bounded [] n) (s : State k n),
      (step ctx s).2 ≤ price.eval (extent n ctx.base)) (rest : Edit k r) : Edit k r :=
  ⟨.add price rest.bound, fun {n} inputs s =>
    let ctx : Scope bounded [] n := ⟨inputs, fun i => Fin.elim0 i⟩
    let pass := step ctx s
    let out := rest.run inputs pass.1
    ⟨out.data, out.result, pass.2 + out.work, Nat.add_le_add (safe ctx s) out.paid⟩⟩

private def instruction (f : ArrayFn) (r : Bool) :
    ArrayStmt → Except String (Edit f.params.length r → Edit f.params.length r)
  | .bounded limit body => do
    let (visits, path) ← compileRepeat f limit body
    return before (path.scanCost visits) (fun ctx => path.scan ctx visits)
      (fun ctx => path.scan_paid ctx visits)
  | .atIndex cursor array offset hit miss => do
    let guard ← compileGuard f cursor offset hit miss array
    return before (.lit guard.cost) (fun ctx s =>
      let out := (guard.run ctx s).val
      (out.state, out.work)) (fun ctx s => (guard.run ctx s).property)
  | .set name expr => do
    let i ← wordIndex f name
    let v ← formula (param f) expr
    let act := Action.assign (scope := Scope bounded []) i v.read v.cost
    return before (.lit act.cost) (fun ctx s => (act.run ctx s, act.cost))
      (fun _ _ => Nat.le_refl _)
  | _ => throw "a fixed edit with readers accepts set, if, if index, repeat and return; use a separate stream for growth"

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
        (Stream.growth none args b.data.size (0 + Stream.bill rates inputs)) 0 f.returnsWord :=
    let out := edit.run inputs (⟨b.data.toVector, init.frame.run args⟩ : State _ b.data.size)
    let after : Buffer := ⟨out.data.toArray, b.capacity, by simpa using b.fits⟩
    ⟨.ok out.result, after, init.frame.cost + out.work, 0,
      Nat.le_trans (Nat.add_le_add_left out.paid _) (pub.grant b inputs args.toList),
      by simp [after], by simp [after], 0, by simp [Completion.isFull]⟩
  return {
    decl := f, bound := pub.bound, emits := rates, markers := 0, plan := pub.plan
    ceiling := pub.ceiling, run
    fixed := some ⟨direct, fun _ _ _ _ => ⟨rfl, rfl, Vector.size_toArray _, rfl⟩⟩
  }

def compile (f : ArrayFn) : Except String StreamFn := do
  let init ← prepareLocals f
  let scope := { f with params := init.names }
  let rules : BlockRules _ (Edit init.names.length f.returnsWord) f.returnsWord :=
    ⟨param scope, exit, branch, instruction scope f.returnsWord⟩
  let ending := (implicitExit f.returnsWord).map exit
  publish f init (← rules.compile ending f.body)

end Edit
end V.Borrow.Indexed
