import V2.Loan.Bound

/-! Certified addressing for grouped visits and the logarithmic interval
invariant for a partition-point query. All positions use natural arithmetic. -/

namespace V2.Loan

/-- A group occupies `width` successive cells. A derived position can
advance by at most that stride, with an offset in the first group. -/
structure Affine where
  width : Nat
  stride : Nat
  offset : Nat
  reverse : Bool
  stepFits : stride ≤ width
  offsetFits : offset < width
  deriving Repr

def Affine.atIndex (a : Affine) (size i : Nat) : Nat :=
  let pos := i*a.stride + a.offset
  if a.reverse then size - 1 - pos else pos

theorem Affine.in_bounds (a : Affine) {size i : Nat} (h : i < size/a.width) :
    a.atIndex size i < size := by
  have cap := Nat.mul_le_of_le_div _ _ _ (show i+1 ≤ size/a.width from h)
  rw [Nat.succ_mul] at cap
  have := Nat.mul_le_mul_left i a.stepFits
  have := a.offsetFits
  simp only [atIndex]
  split <;> omega

/-- Candidate boundaries lie in the closed interval [lo,hi]. Elements
that still need a test have indices in the half-open interval [lo,hi). -/
structure Window where
  lo : Nat
  hi : Nat

namespace Window

def step (accept : Nat → Bool) (w : Window) : Window :=
  if w.lo < w.hi then
    let mid := (w.lo + w.hi) / 2
    if accept mid then ⟨mid+1, w.hi⟩ else ⟨w.lo, mid⟩
  else w

def seek (accept : Nat → Bool) : Nat → Window → Window
  | 0, w => w
  | k+1, w => seek accept k (w.step accept)

private theorem narrow {test : Nat → Bool} {size cut : Nat}
    (shape : ∀ i, i < size → (test i = true ↔ i < cut))
    (k : Nat) (w : Window) (lo : w.lo ≤ cut) (hi : cut ≤ w.hi)
    (fit : w.hi ≤ size) (width : w.hi - w.lo < 2^k) :
    (w.seek test k).lo = cut := by
  induction k generalizing w with
  | zero => simp only [seek]; simp only [Nat.pow_zero] at width; omega
  | succ k ih =>
    rw [Nat.pow_succ] at width
    rw [seek, step]
    split
    · have ok := shape ((w.lo+w.hi)/2) (by omega)
      dsimp only
      split
      · rename_i yes
        have := ok.mp yes
        apply ih <;> dsimp <;> omega
      · rename_i no
        have := mt ok.mpr no
        apply ih <;> dsimp <;> omega
    · exact ih _ lo hi fit (by omega)

/-- For a predicate true exactly before `cut`, a logarithmic number of
probes locates that cut, including the two endpoints. -/
theorem seek_spec {test : Nat → Bool} {size cut n : Nat}
    (shape : ∀ i, i < size → (test i = true ↔ i < cut))
    (valid : cut ≤ size) (bound : size ≤ n) :
    (seek test (bits n) ⟨0,size⟩).lo = cut := by
  apply narrow shape _ _ (Nat.zero_le _) valid (Nat.le_refl _)
  simp only [Nat.sub_zero]
  apply Nat.lt_of_le_of_lt bound
  by_cases z : n = 0
  · simp [bits, z]
  · simpa [bits, z] using (Nat.lt_log2_self (n := n))

end Window
end V2.Loan
