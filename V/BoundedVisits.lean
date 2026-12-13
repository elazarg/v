import V.VisitSum

namespace V.Borrow.Stream

/-- Price visits at successive possible lengths until growth stops.
    The remaining visits all pay for the same length, even if the
    destination already exceeded the limit at entry. -/
def cappedVisits (visit : Cost) (d m limit : Nat) : Nat :=
  let a := min m (limit - d)
  visits visit true d a + (m - a) * visit.eval (d + a)

@[simp] theorem cappedVisits_zero (visit : Cost) (d limit : Nat) :
    cappedVisits visit d 0 limit = 0 := by
  simp [cappedVisits]

private theorem cappedVisits_succ (visit : Cost) (d m limit : Nat) :
    cappedVisits visit d (m + 1) limit =
      visit.eval d + cappedVisits visit (d + min 1 (limit - d)) m limit := by
  by_cases h : d < limit
  · have step : min 1 (limit - d) = 1 := by omega
    have size : min (m + 1) (limit - d) = min m (limit - (d + 1)) + 1 := by omega
    simp only [cappedVisits, step, size, visits, Bool.toNat_true, Nat.add_sub_add_right,
      Nat.add_assoc, Nat.add_comm 1]
  · simp [cappedVisits, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h), Nat.succ_mul, Nat.add_comm]

private theorem cappedVisits_mono (visit : Cost) (m limit : Nat) {d e : Nat} (h : d ≤ e) :
    cappedVisits visit d m limit ≤ cappedVisits visit e m limit := by
  induction m generalizing d e with
  | zero => simp
  | succ m ih =>
    rw [cappedVisits_succ, cappedVisits_succ visit e]
    exact Nat.add_le_add (Cost.eval_mono visit h) (ih (by omega))

theorem cappedVisits_le (visit : Cost) (d m limit : Nat) :
    cappedVisits visit d m limit ≤ visits visit true d m := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [cappedVisits_succ, visits, Bool.toNat_true]
    exact Nat.add_le_add_left (Nat.le_trans (cappedVisits_mono visit m limit (by omega))
      (ih (d + 1))) _

theorem cappedVisits_step (visit : Cost) (d e m limit : Nat)
    (h : e ≤ d + min 1 (limit - d)) :
    visit.eval d + cappedVisits visit e m limit ≤ cappedVisits visit d (m + 1) limit := by
  rw [cappedVisits_succ]
  exact Nat.add_le_add_left (cappedVisits_mono visit m limit h) _

end V.Borrow.Stream
