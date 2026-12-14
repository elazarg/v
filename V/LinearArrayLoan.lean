import V.ArrayRoutine
import V.FallibleLoan

namespace V.Linear.Code
open Owned

variable {k j : Nat} {r : Bool}
  (p : Borrow.Program j r) (args : Vector (Operand k) j)
  (price : Time k) (sound : ∀ n xs, p.bound.eval n ≤ price.eval n xs)

/-- One replacement block can be live alongside the input. The general
    program interface supplies no separate refusal bound, so use its
    published price for both exits. -/
private def arrayPolicy : Loan.Policy k where
  fee := 1 + j
  depth := p.depth
  price := price
  refusal := price
  storage := (Form.capacity.scale 2).add (.const 1)
  success := .any

/-- Use the same concrete entry check and execution as the pool. The
    helper's result word, if any, is discarded on a plain borrow. -/
def borrowGrowing : Body k .array arrayLoanResult :=
  let policy := arrayPolicy p price
  ⟨policy.flow, fun xs b space gate => do
    let b : Buffer := b
    let grant := p.entryCost b.data.size b.capacity
    gate (policy.fee + grant)
    let initial := b.capacity
    let words := args.map (Operand.read xs)
    let out := p.run b words space
    let peak := out.after.capacity + out.scratch - initial
    have funded : grant ≤ price.eval (cells b - 1) xs := by
      have bound := Nat.le_trans (sound _ xs) (price.mono xs b.fits)
      simp [grant, Borrow.Program.entryCost, cells]
      split <;> omega
    return ⟨_, Loan.covers (payload := .array) (before := b) policy arrayLoanResult.name
      out.full out.after grant out.work out.work peak ⟨Nat.le_refl _, p.entryPaid b words space⟩
      rfl (by change 1 + out.after.capacity ≤ 1 + b.capacity + peak; unfold peak initial; omega)
      (by have := out.fits; unfold peak initial; omega) xs funded
      (by
        change peak ≤ policy.storage.eval (1 + b.capacity - 1) xs
        have := out.storage
        simp [policy, arrayPolicy, peak, initial]
        omega)
      (fun _ => Path.any_rel)
      (fun full => by
        obtain ⟨same, scratch⟩ := out.unchanged full
        exact ⟨same, by simp [peak, initial, same, scratch],
          Nat.le_trans (p.entryPaid b words space) funded⟩)⟩⟩

variable (xs : Vector Word k) (b : Buffer) (space : Nat) (gate : Nat → Except String Unit)

theorem borrowGrowing_denied {msg : String}
    (denied : gate (1 + j + p.entryCost b.data.size b.capacity) = .error msg) :
    (borrowGrowing p args price sound).run xs b space gate = .error msg := by
  simp only [borrowGrowing, arrayPolicy, denied]; rfl

theorem borrowGrowing_receipt
    (allowed : gate (1 + j + p.entryCost b.data.size b.capacity) = .ok ()) :
    let grant := p.entryCost b.data.size b.capacity
    let out := p.run b (args.map (Operand.read xs)) space
    ∃ receipt, (borrowGrowing p args price sound).run xs b space gate = .ok receipt ∧
      let u := receipt.val
      u.need = 1 + j + grant ∧ u.give = grant - out.work ∧
      u.work = 1 + j + out.work ∧ u.extra = 0 ∧ u.frames = 1 + p.depth ∧
      ((out.full = false ∧ u.out = Sum.inl out.after ∧
        u.peak = out.after.capacity + out.scratch - b.capacity) ∨
       (out.full = true ∧ u.out = Sum.inr (Sum.inl b) ∧ u.peak = 0)) := by
  intro grant out
  simp only [borrowGrowing, arrayPolicy, allowed]
  refine ⟨_, rfl, rfl, rfl, rfl, Nat.sub_self _, rfl, ?_⟩
  by_cases h : out.full = false
  · refine .inl ⟨h, ?_, rfl⟩
    change Loan.result (payload := .array) arrayLoanResult.name out.full out.after = _
    rw [h]; rfl
  · have h : out.full = true := by simpa using h
    obtain ⟨same, scratch⟩ := out.unchanged h
    refine .inr ⟨h, ?_, ?_⟩
    · change Loan.result (payload := .array) arrayLoanResult.name out.full out.after = _
      rw [h, same]; rfl
    · change out.after.capacity + out.scratch - b.capacity = 0
      simp [same, scratch]

end V.Linear.Code
