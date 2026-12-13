import V.Lowering

namespace V.Examples

/-- A manual proof of 1+n ≤ 1+n*n using the same weakening rule as
    the checker. The automatic search now also proves this with cut 1. -/
def quadraticBudget : Summary :=
  Summary.skip.repeatN.weaken (.pure (.add (.lit 1) (.mul .param .param))) (by
    intro n x
    simp only [Cases.eval, Summary.repeatN, Split.get_map, Split.get_pure, Cost.eval]
    have h : ((Summary.skip.post.invariant.get x).price Summary.skip.bound).eval n = 0 := by
      cases x <;> rfl
    rw [h]
    cases n with
    | zero => exact Nat.le_refl _
    | succ n => exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.zero_lt_succ n)) _)

/-- The loop invariant records progress and the cost of all remaining iterations.
    The call pays a dispatch tick, then the increment consumes another tick. -/
private def inv (x n i : Nat) : Assertion :=
  fun y k => y = x + i ∧ k = 3 * (n - i)

/-- A functional and quantitative proof entirely through the public Hoare rules.
    This is the resolved body of `repeat n { call step; }` for `step = inc`. -/
theorem addN (x n : Nat) :
    Triple (fun y k => y = x ∧ k = 1 + 3*n)
      ((Code.repeatN (.call .inc)).run n)
      (fun y k => y = x + n ∧ k = 0) := by
  have iteration (i : Nat) (hi : i < n) :
      Triple (inv x n i) (.seq (.tick id) ((Code.call .inc).run n)) (inv x n (i+1)) := by
    let P : Assertion := fun y k => y = x + i ∧ k = 3 * (n - (i+1))
    have one : Triple (credit P 1) (.tick Nat.succ) (inv x n (i+1)) := by
      apply Triple.tick
      rintro y k ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    apply one.call.call.consequence _ (fun _ _ h => h)
    rintro y k ⟨rfl, rfl⟩
    let z := 3 * (n - (i+1))
    exact ⟨z+2, by unfold z; omega, z+1, rfl, z, rfl, rfl, rfl⟩
  apply (Triple.loop (inv x n) n iteration).call.consequence
  · rintro y k ⟨rfl, rfl⟩
    exact ⟨3*n, Nat.add_comm _ _, rfl, rfl⟩
  · simp [inv]

/-- A second implementation of increment with an extra dispatch tick.
    The backend requires a proof of the same register behavior. -/
def indirect : Backend :=
  { Backend.direct with
    inc := Backend.direct.inc.call
    inc_ok := fun _ => rfl }

#guard (indirect.lower (.repeatN .inc)).val.bound.pretty == "3*n + 1"
#guard (Backend.direct.lower (.repeatN .inc)).val.bound.pretty == "2*n + 1"

end V.Examples
