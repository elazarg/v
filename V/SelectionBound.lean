import V.Reservation

namespace V.Borrow.Stream

/-- Return on a zero limit. Otherwise visit each input word with the
    first parameter as a length cap, then run one fixed-length pass. -/
def selectionPlan (visit finalCost : Cost) : Plan :=
  .guardEq 0 ⟨0, by decide⟩ 1 (.finish (.capped 2 0 visit) 1 (some 0) finalCost)

/-- Starting empty, at most the smaller of the input size and the limit
    can be present for any visit or for the final pass. -/
def selectionBound (visit finalCost : Cost) (k : Word) (m : Nat) : Nat :=
  let r := min m k.val
  if k.val = 0 then 2 else 3 + m * visit.eval r + finalCost.eval r

private theorem growingVisits_le (visit : Cost) (d m : Nat) :
    visits visit true d m ≤ m * visit.eval (d + m) := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [visits, Bool.toNat_true, Nat.succ_mul, Nat.add_comm (m * _)]
    apply Nat.add_le_add (Cost.eval_mono visit (Nat.le_add_right ..))
    rw [show d + (m + 1) = d + 1 + m by omega]
    exact ih (d + 1)

private theorem cappedVisits_empty_le (visit : Cost) (m k : Nat) :
    cappedVisits visit 0 m k ≤ m * visit.eval (min m k) := by
  have first := growingVisits_le visit 0 (min m k)
  simp only [cappedVisits, Nat.sub_zero, Nat.zero_add] at first ⊢
  apply Nat.le_trans (Nat.add_le_add_right first _)
  simp only [← Nat.add_mul, Nat.add_sub_of_le (Nat.min_le_left ..), Nat.le_refl]

theorem selection_quote_le (f : StreamFn) (visit finalCost : Cost)
    (shape : f.plan = selectionPlan visit finalCost) (k : Word) (m : Nat) :
    f.plan.atLengths 0 0 [m] [k] ≤ selectionBound visit finalCost k m := by
  rw [shape]
  simp [selectionPlan, selectionBound, Plan.atLengths, choice, Fin.ext_iff,
    finalLength, cappedCost]
  have := cappedVisits_empty_le visit m k.val
  split <;> omega

theorem selection_work_le (f : StreamFn) (visit finalCost : Cost)
    (shape : f.plan = selectionPlan visit finalCost) (k : Word) (src : Buffer)
    (args : Vector Word f.decl.params.length) (words : args.toList = [k]) (space : Nat) :
    (f.run Buffer.empty [src] args space).work ≤ selectionBound visit finalCost k src.data.size := by
  apply Nat.le_trans (quote_words_sound f Buffer.empty [src] args space).1
  rw [words]
  exact selection_quote_le f visit finalCost shape k src.data.size

end V.Borrow.Stream
