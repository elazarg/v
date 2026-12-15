import V.LinearComposition
import V.LinearScratch
import V.LinearSaved
import V.LinearRetention

namespace V.Linear.Code.Ready
open Owned

variable {k : Nat} {a b : Port}

theorem save (value : Operand k) : (Code.save (a := a) value).Ready (.const 1) := by
  intro xs x s space
  have fits : 1 ≤ s := by simpa using space
  have success : ∃ r, (Code.save value).run xs x s (fun _ => .ok ()) = .ok r ∧
      r.val.need = 3 := by
    simp only [Code.save, fits, ↓reduceDIte]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨r, done, need⟩ := success
  refine ⟨r, fun gate allow => Eq.trans ?_ done⟩
  simp only [Code.save, allow 3 (Nat.le_of_eq need.symm)]

theorem reclaim {body : Body k a b} {r : Form k} (h : body.Ready r) :
    (Code.reclaim body).Ready r := by
  apply of_run h
  intro xs x s gate
  simp only [Code.reclaim]
  cases body.run xs x s gate <;> rfl

theorem bindRange {read : Vector Word k → a.El → Word} {cap : Operand k}
    {bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val} {cost : Nat}
    {body : Body (k+1) a b} {lo : Operand k}
    {low : ∀ xs x, (lo.read xs).val ≤ (read xs x).val} {req : Form (k+1)}
    (h : body.Ready req) :
    (Code.bindRange read cap bound cost body lo low).Ready (req.pass (prices cap)) := by
  unfold Code.bindRange
  apply charge
  intro xs x s space
  rw [Form.eval_pass] at space
  obtain ⟨r, run⟩ := h (extend (read xs x) xs) x s
    (Nat.le_trans (req.monoWords _ (extend_le (bound xs x))) space)
  apply Exists.intro; intro gate allow
  dsimp only
  rw [run gate]
  · rfl
  · exact allow

theorem bindWord {read : Vector Word k → a.El → Word} {cap : Operand k}
    {bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val} {cost : Nat}
    {body : Body (k+1) a b} {req : Form (k+1)} (h : body.Ready req) :
    (Code.bindWord read cap bound cost body).Ready (req.pass (prices cap)) :=
  bindRange h

theorem bindTimed {cost : Nat} {read : Vector Word k → a.El → Timed Word cost}
    {body : Body (k+1) a b} {req : Form (k+1)} (h : body.Ready req) :
    (Code.bindTimed cost read body).Ready (req.pass (prices wordLimit)) := by
  intro xs x s space
  rw [Form.eval_pass] at space
  obtain ⟨r, run⟩ := h (extend (read xs x).val xs) x s
    (Nat.le_trans (req.monoWords _ (extend_le (withinLimit _ xs))) space)
  apply Exists.intro
  intro gate allow
  simp only [Code.bindTimed]
  rw [allow cost, run (fun n => gate (cost + n))]
  · rfl
  · exact fun n le => allow _ (Nat.add_le_add_left le _)
  · exact Nat.le_add_right _ _

theorem testZero (op : Operand k) :
    (Code.testZero (A := a.El) op).Ready (.const 0) := by
  intro xs x s _
  simp only [RespondsAt, Code.testZero]
  split <;> exact ⟨_, fun _ _ => rfl⟩

/-- Consuming a saved word releases one cell before the continuation.
    The capacity baseline for the smaller owner can only decrease. -/
theorem takeWord {body : Body (k+1) a b} {req : Form (k+1)} (h : body.Ready req) :
    (Code.takeWord body).Ready ((reuse req).pass (prices wordLimit)) := by
  apply bindWord
  intro xs x s space
  have cap : cells x.2 - 1 ≤ cells x - 1 := by
    change cells x.2 - 1 ≤ 1 + cells x.2 - 1
    omega
  have := req.mono xs cap
  have := reuse_bound req (cells x - 1) xs
  obtain ⟨r, run⟩ := h xs x.2 (s+1) (by omega)
  apply Exists.intro; intro gate allow
  simp only [Code.releaseOne]
  rw [run gate]
  · rfl
  · exact allow

/-- With no mandatory work on either path, a missing scratch header is
    an ordinary refusal. Otherwise fund a header and the success path. -/
def scratchSpace (body refused : Form k) : Form k :=
  if body.dominated (.const 0) && refused.dominated (.const 0) then .const 0
  else (Form.const 1).add (body.after (.const 1))

theorem scratch {body : Body k (.pair .array a) (.pair .array b)} {refused : Body k a b}
    {r t : Form k} (h : body.Ready r) (hr : refused.Ready t) :
    (Code.scratch body refused).Ready (scratchSpace r t) := by
  unfold Code.scratch
  apply charge
  intro xs x s space
  unfold scratchSpace at space
  cases s with
  | zero =>
    have zero : t.dominated (.const 0) = true := by
      split at space
      · exact (Bool.and_eq_true_iff.mp ‹_›).2
      · simp at space
    obtain ⟨u, run⟩ := hr.responsive zero xs x 0
    apply Exists.intro; intro gate allow
    dsimp only
    rw [run gate]
    · rfl
    · exact allow
  | succ s =>
    have room : r.eval (cells (Buffer.empty, x) - 1) xs ≤ s := by
      split at space
      · have zero := (Bool.and_eq_true_iff.mp ‹_›).1
        exact Nat.le_trans (Form.eval_le_of_dominated zero _ _) (by simp)
      · rw [Form.eval_add, Form.eval_after, Form.eval_const] at space
        apply Nat.le_trans (r.mono xs (show cells (Buffer.empty, x) - 1 ≤ cells x - 1 + 1 from ?_))
        · omega
        · change 1 + cells x - 1 ≤ cells x - 1 + 1
          omega
    have ready := h.seq (ofResponsive (Responsive.skip.charge 0))
    rw [Form.thenSpace_zero] at ready
    obtain ⟨u, run⟩ := ready xs (Buffer.empty, x) s room
    apply Exists.intro; intro gate allow
    dsimp only
    rw [run gate]
    · rfl
    · exact allow

end V.Linear.Code.Ready
