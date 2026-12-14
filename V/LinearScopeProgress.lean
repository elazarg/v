import V.LinearComposition
import V.LinearScratch
import V.LinearSaved
import V.LinearRetention

namespace V.Linear.Code.Responsive
open Owned

variable {k : Nat} {a b : Port}

theorem reclaim {body : Body k a b} (h : body.Responsive) :
    (Code.reclaim body).Responsive := by
  apply of_run h
  intro xs x s gate
  simp only [Code.reclaim]
  cases body.run xs x s gate <;> rfl

theorem bindRange {read : Vector Word k → a.El → Word} {cap : Operand k}
    {bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val} {cost : Nat}
    {body : Body (k+1) a b} {lo : Operand k}
    {low : ∀ xs x, (lo.read xs).val ≤ (read xs x).val} (h : body.Responsive) :
    (Code.bindRange read cap bound cost body lo low).Responsive := by
  unfold Code.bindRange
  apply charge
  intro xs x s
  obtain ⟨r, run⟩ := h (extend (read xs x) xs) x s
  apply Exists.intro; intro gate allow
  dsimp only
  rw [run gate]
  · rfl
  · exact allow

theorem bindWord {read : Vector Word k → a.El → Word} {cap : Operand k}
    {bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val} {cost : Nat}
    {body : Body (k+1) a b} (h : body.Responsive) :
    (Code.bindWord read cap bound cost body).Responsive :=
  bindRange h

theorem ifZero {op : Operand k} {yes no : Body k a b}
    (hy : yes.Responsive) (hn : no.Responsive) :
    (Code.ifZero op yes no).Responsive := by
  apply charge
  apply seq _ (hy.branch hn)
  intro xs x s
  simp only [Code.testZero]
  split <;> exact ⟨_, fun _ _ => rfl⟩

theorem takeWord {body : Body (k+1) a b} (h : body.Responsive) :
    (Code.takeWord body).Responsive := by
  apply bindWord
  intro xs x s
  obtain ⟨r, run⟩ := h xs x.2 (s+1)
  apply Exists.intro; intro gate allow
  simp only [Code.releaseOne]
  rw [run gate]
  · rfl
  · exact allow

theorem scratch {body : Body k (.pair .array a) (.pair .array b)} {refused : Body k a b}
    (h : body.Responsive) (hr : refused.Responsive) :
    (Code.scratch body refused).Responsive := by
  unfold Code.scratch
  apply charge
  intro xs x s
  cases s with
  | zero =>
    obtain ⟨r, run⟩ := hr xs x 0
    apply Exists.intro; intro gate allow
    dsimp only
    rw [run gate]
    · rfl
    · exact allow
  | succ s =>
    obtain ⟨r, run⟩ := (h.seq (skip.charge 0)) xs (Buffer.empty, x) s
    apply Exists.intro; intro gate allow
    dsimp only
    rw [run gate]
    · rfl
    · exact allow

end V.Linear.Code.Responsive
