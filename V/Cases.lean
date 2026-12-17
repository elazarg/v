import V.Refinement

/-!
# Proving data laws by the cases of a call

The concrete transformer follows the same program as `Prog.wp`.
Distribute the continuation over the result of a fallible operation
before going through the compiler's products and sums. This leaves a
case analysis on the actual decision, with one output per path.
-/
namespace V.Store

private def splitResult {α β : Type} (r : Sum α β × Usage) (Q : Prog.Post (Sum α β)) : Prop :=
  r.1.elim (fun a => Q (.inl a, r.2)) (fun b => Q (.inr b, r.2))

private theorem splitResult_sound {α β : Type} (r : Sum α β × Usage) (Q : Prog.Post (Sum α β)) :
    splitResult r Q → Q r := by
  rcases r with ⟨_ | _, _⟩ <;> exact id

private def byKind : (k : Static.Kind) → k.denote × Usage → Prog.Post k.denote → Prop
  | .sum .., r, Q => splitResult r Q
  | _, r, Q => Q r

private theorem byKind_sound (k : Static.Kind) (r : k.denote × Usage) (Q : Prog.Post k.denote) :
    byKind k r Q → Q r := by
  cases k <;> first | exact id | exact splitResult_sound r Q

def casesOf : Prog.Transformer Op
  | _, _, .reserve w, x, s, Q => splitResult (sem (.reserve w) x s) Q
  | _, _, .request n, x, s, Q => splitResult (sem (.request n) x s) Q
  | _, _, .testLen n, x, s, Q => splitResult (sem (.testLen n) x s) Q
  | _, _, @Op.edit a b e, x, s, Q => byKind b (sem (.edit e) x s) Q
  | _, _, op, x, s, Q => Q (sem op x s)

theorem casesOf_sound {α β : Type} (op : Op α β) (x : α) (s : Nat) (Q : Prog.Post β) :
    casesOf op x s Q → Q (sem op x s) := by
  cases op
  case edit => exact byKind_sound _ _ _
  all_goals first | exact id | exact splitResult_sound _ _

end V.Store

namespace V.Named.Signature
open Store
variable {b : Signature} {p : Procedure}

def casesOf (ok : b.accepts p = true) (x : b.Input) (s : Nat) (Q : b.Output → Prop) : Prop :=
  (b.bind p ok).code.transform Store.casesOf x s (fun r => Q r.1)

theorem casesOf_sound (ok : b.accepts p = true) (x : b.Input) (s : Nat) (Q : b.Output → Prop)
    (proof : casesOf ok x s Q) : Q (((b.bind p ok).code.run sem x s).1) :=
  Prog.transform_sound Store.casesOf_sound _ x s (fun r => Q r.1) proof

theorem certify (ok : b.accepts p = true) {law : b.Law}
    (proof : ∀ x s, casesOf ok x s (law x s)) : b.certifies law p :=
  (certifies_iff ok law).mpr fun x s => casesOf_sound ok x s _ (proof x s)

end V.Named.Signature

namespace V.Buffer

/-- Apply a continuation to both reservation outcomes, with the exact
entry-space inequality in scope on each branch. -/
theorem reserve_cases (b : Buffer) (width free : Nat) {yes : Pending → Prop} {no : Buffer → Prop}
    (ready : ∀ p, b.required width ≤ free → b.reserve width free = .inl p → yes p)
    (refused : free < b.required width → no b) :
    (b.reserve width free).elim yes no := by
  cases h : b.reserve width free with
  | inl p => exact ready p ((ready_iff ..).mp ⟨p,h⟩) h
  | inr old =>
    obtain ⟨rfl, small⟩ := (refused_iff ..).mp h
    exact refused small

end V.Buffer
