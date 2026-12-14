namespace V.Borrow.Traversal

/-- A missing transition stops for free. To charge for a break, return
    the updated state and its cost, then stop from that state. -/
abbrev Step (σ : Type) := σ → Option (σ × Nat)

variable {σ : Type}

/-- Run at most the supplied number of transitions. At zero fuel the
    current state and accumulated work are returned without calling `step`. -/
def run (step : Step σ) (s : σ) (work : Nat) : Nat → σ × Nat
  | 0 => (s, work)
  | left + 1 =>
    match step s with
    | none => (s, work)
    | some (next, charge) => run step next (work + charge) left

theorem stopped {step : Step σ} {s : σ} (stop : step s = none) (work left : Nat) :
    run step s work left = (s, work) := by
  cases left <;> simp [run, stop]

/-- Bounding the work does not require a progress measure or a final state. -/
theorem paid {step : Step σ} {rate : Nat}
    (price : ∀ s t c, step s = some (t, c) → c ≤ rate)
    (s : σ) (work left : Nat) : (run step s work left).2 ≤ work + rate * left := by
  induction left generalizing s work with
  | zero => simp [run]
  | succ left ih =>
    rw [run, Nat.mul_succ]
    split
    · exact Nat.le_add_right ..
    · apply Nat.le_trans (ih ..)
      have := price _ _ _ ‹_›
      omega

theorem preserve {step : Step σ} (inv : σ → Prop)
    (keep : ∀ s t c, inv s → step s = some (t, c) → inv t)
    (s : σ) (work left : Nat) (init : inv s) : inv (run step s work left).1 := by
  induction left generalizing s work with
  | zero => exact init
  | succ left ih =>
    rw [run]
    split
    · exact init
    · exact ih _ _ (keep _ _ _ init ‹_›)

/-- A logarithmic traversal stops exactly at width zero. Every transition
    at least halves the width and costs at most `rate`. Width is proof-only. -/
def Valid (step : Step σ) (width : σ → Nat) (rate : Nat) : Prop :=
  ∀ s, match step s with
  | none => width s = 0
  | some (next, charge) => 0 < width s ∧ 2 * width next ≤ width s ∧ charge ≤ rate

theorem terminal {step : Step σ} {width : σ → Nat} {rate : Nat}
    (ok : Valid step width rate) (s : σ) : width s = 0 ↔ step s = none := by
  have h := ok s
  cases eq : step s with
  | none => simp [eq] at h; simp [h]
  | some pair =>
    obtain ⟨t, c⟩ := pair
    simp only [eq] at h
    simp [Nat.ne_of_gt h.1]

theorem complete {step : Step σ} {width : σ → Nat} {rate : Nat}
    (ok : Valid step width rate) (s : σ) (work left : Nat) (small : width s < 2 ^ left) :
    width (run step s work left).1 = 0 ∧ (run step s work left).2 ≤ work + rate * left := by
  refine ⟨?_, paid (step := step) ?_ s work left⟩
  · induction left generalizing s work with
    | zero => simp [run] at *; omega
    | succ left ih =>
      have h := ok s
      rw [Nat.pow_succ] at small
      rw [run]
      split <;> rename_i eq <;> rw [eq] at h
      · exact h
      · have := h.2.1
        exact ih _ _ (by omega)
  · intro x y c eq
    have h := ok x
    rw [eq] at h
    exact h.2.2

end V.Borrow.Traversal
