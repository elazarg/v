import V.Proof.Export
import Lean.Meta.Tactic.Simp.Main
import Lean.Meta.Transform

/-!
# Equations for proof authors

Normalize the symbolic continuation with a fixed set of rules. The
caller checks the resulting equality against the original V binding.
-/
namespace V.Proof
open Lean Meta

/-- A check may carry the entire context in each arm. Push its
continuation inside the decision to expose the original variables. -/
private theorem elim_if {α β : Type} (yes : α → Prop) (no : β → Prop)
    (cond : Prop) [Decidable cond] (x y : Sum α β) :
    Sum.elim yes no (if cond then x else y) =
      (if cond then Sum.elim yes no x else Sum.elim yes no y) := by
  split <;> rfl

/-- Commuting a continuation through distribution lets a match on an
input sum show the two arms directly. -/
private theorem elim_elim {α β γ δ : Type} (yes : γ → Prop) (no : δ → Prop)
    (left : α → Sum γ δ) (right : β → Sum γ δ) (x : Sum α β) :
    Sum.elim yes no (Sum.elim left right x) =
      Sum.elim (fun a => Sum.elim yes no (left a)) (fun b => Sum.elim yes no (right b)) x := by
  cases x <;> rfl

private theorem flag_zero (b : Bool) : (Scalar.flag b).toNat = 0 ↔ b = false := by
  cases b <;> decide

/-- Every in-place loan preserves the length used by subsequent checks. -/
theorem edit_length (f : Loan.Func) (b : Buffer) (rs : List (List Store.Word))
    (args : List Store.Word) :
    (Named.editBuffer f b rs args).2.data.length = b.data.length :=
  f.length ..

/-- Read a comparison as a proposition and use the branch hypothesis
when simplifying its continuation. Word operations keep their width. -/
def simplifyCases (e : Expr) : MetaM Simp.Result := do
  let mut rules : SimpTheorems := {}
  for name in [``elim_if, ``elim_elim, ``Sum.elim_inl, ``Sum.elim_inr,
      ``edit_length, ``flag_zero, ``decide_eq_false_iff_not, ``beq_eq_false_iff_ne,
      ``bne_eq_false_iff_eq, ``ite_not, ``ite_true, ``ite_false, ``Nat.min_eq_left,
      ``BitVec.ofNat_add, ``BitVec.ofNat_toNat, ``BitVec.setWidth_eq] do
    rules ← rules.addConst name
  for name in [``Scalar.Bin.eval, ``Scalar.Un.eval] do
    rules ← rules.addDeclToUnfold name
  let congr := addSimpCongrTheoremEntry {} (← mkSimpCongrTheorem ``ite_congr 1000)
  let ctx ← Simp.mkContext { contextual := true } #[rules] congr
  return (← simp e ctx).1

/-- Keep these results intact during readback, and give repeated ones
a name in the checked equation. -/
def opaqueResult (e : Expr) : Bool :=
  e.isAppOfArity ``Named.editBuffer 4 || e.isAppOfArity ``Store.write 2 ||
    e.isAppOfArity ``Store.trim 1 || e.isAppOfArity ``Store.push 2 ||
    e.isAppOfArity ``Pending.finish 2 || e.isAppOfArity ``Pending.cancel 1

/-- Occurrences available throughout this expression. Never pull a call
out of a lambda or out of just one side of a conditional. -/
private partial def results (e : Expr) : MetaM (List Expr) := withIncRecDepth do
  if opaqueResult e then return [e]
  if e.isAppOfArity ``ite 5 then
    let a := e.getAppArgs
    let yes ← results a[3]!
    let no ← results a[4]!
    return (← results a[1]!) ++ (yes.filter no.contains) ++ (no.filter yes.contains)
  match e with
  | .app f x => return (← results f) ++ (← results x)
  | .proj _ _ x | .mdata _ x => results x
  | _ => return []

/-- Name shared results in a decision or at a leaf. This changes the
equation only by zeta reduction and says nothing about execution cost. -/
def shareResults (post e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    unless t.isAppOfArity ``ite 5 || (t.isApp && t.appFn! == post) do return .continue
    let calls ← results t
    let some call := calls.find? (fun c => calls.count c > 1) | return .continue
    withLetDecl `result (← inferType call) call fun x => do
      let body := t.replace fun v => if v == call then some x else none
      return .visit (← mkLetFVars #[x] body))

end V.Proof
