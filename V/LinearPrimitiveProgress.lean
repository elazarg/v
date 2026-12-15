import V.LinearComposition
import V.LinearWalk
import V.LinearPatch
import V.LinearTrim
import V.LinearReserve
import V.LinearExport

namespace V.Linear
open Owned

namespace Code.Responsive
variable {k : Nat} {a b : Port}
  {A B : Type} [Footprint A] [Footprint B] [Tagged A] [Tagged B]

theorem left : (Code.left (k := k) (A := A) (B := B)).Responsive :=
  fun _ _ _ => ⟨_, fun _ _ => rfl⟩

theorem right : (Code.right (k := k) (A := A) (B := B)).Responsive :=
  fun _ _ _ => ⟨_, fun _ _ => rfl⟩

theorem swap : (Code.swap (k := k) (a := a) (b := b)).Responsive :=
  fun _ _ _ => ⟨_, fun _ _ => rfl⟩

theorem fill (x : Operand k) : (Code.fill x).Responsive :=
  fun _ _ _ => ⟨_, fun _ _ => rfl⟩

theorem cancel : (Code.cancel (k := k)).Responsive :=
  fun _ _ _ => ⟨_, fun _ _ => rfl⟩

theorem cancelWalk : (Code.cancelWalk (k := k)).Responsive :=
  fun _ _ _ => ⟨_, fun _ _ => rfl⟩

theorem reserve (count : Operand k) : (Code.reserve count).Responsive := by
  unfold Code.reserve
  apply seq _ (left.branch (left.seq right))
  intro xs b s
  let r := (Owned.reserve (count.read xs).val).run b s
  apply Exists.intro
  intro gate allow
  dsimp only
  rw [allow r.need]
  · rfl
  · exact Nat.le_refl _

theorem start : (Code.start (k := k)).Responsive := by
  unfold Code.start
  apply seq _ (left.branch (left.seq right))
  intro xs b s
  apply Exists.intro
  intro gate allow
  dsimp only
  rw [allow 2]
  · rfl
  · exact Nat.le_of_eq (Walk.start_spec b s).1.symm

theorem advance (formula : Borrow.Formula (Borrow.Digit k)) :
    (Code.advance formula).Responsive := by
  unfold Code.advance
  apply seq _ (left.branch (left.seq right))
  intro xs w s
  apply Exists.intro
  intro gate allow
  dsimp only
  rw [allow]
  · rfl
  · simp only [Walk.advance]
    split <;> simp_all

theorem patch (values : List (Operand k)) : (Code.patch values).Responsive := by
  intro xs b s
  by_cases fit : values.length ≤ b.data.size
  · obtain ⟨u, run, need, _⟩ := patch_ok values xs b s (fun _ => .ok ()) fit rfl
    refine ⟨u, fun gate allow => Eq.trans ?_ run⟩
    simp only [Code.patch, fit, ↓reduceDIte, allow _ (Nat.le_of_eq need.symm)]
    rfl
  · obtain ⟨u, run, _, need, _⟩ := patch_short values xs b s (fun _ => .ok ()) (Nat.lt_of_not_le fit) rfl
    refine ⟨u, fun gate allow => Eq.trans ?_ run⟩
    simp only [Code.patch, fit, ↓reduceDIte, allow _ (Nat.le_of_eq need.symm)]
    rfl

theorem trim (n : Operand k) (side : TrimEnd) (bound : ExtentBound) :
    (Code.trim n side bound).Responsive := by
  intro xs b s
  by_cases fit : (n.read xs).val ≤ b.data.size
  · obtain ⟨u, run, need, _⟩ := trim_ok n side bound xs b s (fun _ => .ok ()) fit rfl
    refine ⟨u, fun gate allow => Eq.trans ?_ run⟩
    simp only [Code.trim, fit, ↓reduceDIte, allow _ (Nat.le_of_eq need.symm)]
    rfl
  · obtain ⟨u, run, _, need, _⟩ := trim_short n side bound xs b s (fun _ => .ok ()) (Nat.lt_of_not_le fit) rfl
    refine ⟨u, fun gate allow => Eq.trans ?_ run⟩
    simp only [Code.trim, fit, ↓reduceDIte, allow _ (Nat.le_of_eq need.symm)]
    rfl

end Code.Responsive

theorem Function.export_ready (f : Function) :
    f.exportBody.Ready f.requiredSpace := by
  unfold exportBody
  split
  · exact f.ready
  · apply f.ready.of_run
    intro xs x s gate
    simp only
    cases f.body.run xs x s gate <;> rfl

end V.Linear
