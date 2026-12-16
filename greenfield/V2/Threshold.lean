import V2.Bill

/-!
# Inverting the public budget

A bill is monotone in the input size. Reuse the logarithmic partition
search from fixed-length loans to find the first size that exceeds a
limit. During the search, clamp intermediate step prices one past the
limit so even high-degree products remain small.
-/

namespace V2.Named.Bill

private theorem cap_mul (x y ceiling : Nat) :
    min (min x ceiling * y) ceiling = min (x * y) ceiling := by
  by_cases small : x ≤ ceiling
  · rw [Nat.min_eq_left small]
  by_cases zero : y = 0
  · simp [zero]
  have large := Nat.le_of_not_ge small
  have left := Nat.le_mul_of_pos_right ceiling (Nat.pos_of_ne_zero zero)
  have right := Nat.le_trans large (Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero zero))
  rw [Nat.min_eq_right large, Nat.min_eq_right left, Nat.min_eq_right right]

private def capped (ceiling n : Nat) : Loan.Bound → Nat
  | .lit k => min k ceiling
  | .size => min n ceiling
  | .depth => min (Loan.bits n) ceiling
  | .add x y => min (capped ceiling n x + capped ceiling n y) ceiling
  | .mul x y => min (capped ceiling n x * capped ceiling n y) ceiling
  | .join x y => max (capped ceiling n x) (capped ceiling n y)

private theorem capped_eq (ceiling n : Nat) (p : Loan.Bound) :
    capped ceiling n p = min (p.eval n) ceiling := by
  induction p with
  | lit | size | depth => rfl
  | add _ _ a b | join _ _ a b => simp only [capped, Loan.Bound.eval, a, b]; omega
  | mul x y a b =>
    simp only [capped, Loan.Bound.eval, a, b]
    rw [cap_mul, Nat.mul_comm, cap_mul, Nat.mul_comm]

private def fits (b : Bill) (limits : Budget) (n : Nat) : Bool :=
  decide (b.offer.frames.peak ≤ limits.frames) &&
  decide (2*n + b.offer.cells.peak ≤ limits.cells) &&
  decide (n + capped (limits.steps + 1) (n + b.growth) b.offer.steps ≤ limits.steps)

private theorem fits_iff (b : Bill) (limits : Budget) (n : Nat) :
    b.fits limits n = true ↔ (b.budget n).steps ≤ limits.steps ∧
      (b.budget n).cells ≤ limits.cells ∧ (b.budget n).frames ≤ limits.frames := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, capped_eq, budget]
  omega

private theorem smaller (b : Bill) (limits : Budget) {x y : Nat} (le : x ≤ y)
    (ok : b.fits limits y = true) : b.fits limits x = true := by
  have price := b.offer.steps.mono (Nat.add_le_add_right le b.growth)
  simp only [fits_iff, budget] at *
  omega

/-- Existence of the cut is used only in the proof. The executable
search uses the bit length of the upper endpoint. -/
private theorem boundary (b : Bill) (limits : Budget) (hi : Nat)
    (over : b.fits limits hi ≠ true) :
    ∃ cut ≤ hi, ∀ n, b.fits limits n = true ↔ n < cut := by
  induction hi with
  | zero =>
    refine ⟨0, Nat.le_refl _, fun n => ⟨?_, by omega⟩⟩
    intro ok
    exact False.elim (over (b.smaller limits (Nat.zero_le n) ok))
  | succ k ih =>
    by_cases last : b.fits limits k = true
    · refine ⟨k+1, Nat.le_refl _, fun n => ⟨?_,?_⟩⟩
      · intro ok
        exact Nat.lt_of_not_ge fun ge => over (b.smaller limits ge ok)
      · exact fun lt => b.smaller limits (Nat.le_of_lt_succ lt) last
    · obtain ⟨cut, le, result⟩ := ih last
      exact ⟨cut, Nat.le_succ_of_le le, result⟩

/-- Exclusive upper size. Zero means that even an empty input fails. -/
def threshold (b : Bill) (limits : Budget) : Nat :=
  let hi := min limits.steps (limits.cells / 2) + 1
  (Loan.Window.seek (b.fits limits) (Loan.bits hi) ⟨0,hi⟩).lo

theorem threshold_iff (b : Bill) (limits : Budget) (n : Nat) :
    n < b.threshold limits ↔ (b.budget n).steps ≤ limits.steps ∧
      (b.budget n).cells ≤ limits.cells ∧ (b.budget n).frames ≤ limits.frames := by
  let hi := min limits.steps (limits.cells / 2) + 1
  have over : b.fits limits hi ≠ true := by
    simp only [ne_eq, fits_iff, budget, hi]
    omega
  obtain ⟨cut, le, region⟩ := b.boundary limits hi over
  have found : b.threshold limits = cut :=
    Loan.Window.seek_spec (fun i _ => region i) le (Nat.le_refl hi)
  rw [found, ← region n, fits_iff]

end V2.Named.Bill
