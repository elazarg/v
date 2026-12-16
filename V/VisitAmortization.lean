import V.IndexPath

namespace V.Borrow

namespace Indexed.Path

/-- Each continuing visit receives the idle allowance. A stride pays the
    remaining peak charge, rounded up per unit of cursor progress. -/
def amortizedCost (peak : Nat) (limit : Limit) (stride idle last : Nat) : Cost :=
  .add (.add (.lit (2 + last)) (.mul (.lit idle) limit.bound))
    (.mul (.lit ((peak - idle + stride - 1) / stride)) .param)

private theorem slope_paid (peak stride idle : Nat) (pos : 0 < stride) :
    peak ≤ idle + ((peak - idle + stride - 1) / stride) * stride := by
  rw [Nat.mul_comm]
  have := Cost.round_up (peak - idle) pos
  omega

/-- Progress draws on the remaining distance to the extent. A break
    consumes a separate reserve and may change the cursor arbitrarily. -/
theorem amortized_paid {k n : Nat} {m : List Domain}
    (body : Path bounded k m Nat) (ctx : Scope bounded m n) (limit : Limit)
    (s : State k n) (cursor : Fin k) (stride idle last : Nat) (pos : 0 < stride)
    (price : ∀ x : State k n, let out := (body.run ctx x).val
      if out.next.isSome then
        ((out.state.vars[cursor] = x.vars[cursor] ∧ out.work ≤ idle) ∨
          (x.vars[cursor].val + stride ≤ out.state.vars[cursor].val ∧
            out.state.vars[cursor].val ≤ extent n ctx.base))
      else out.work ≤ last) :
    (body.scan ctx limit s).work ≤
      (amortizedCost body.cost limit stride idle last).eval (extent n ctx.base) := by
  let size := extent n ctx.base
  let slope := (body.cost - idle + stride - 1) / stride
  let scope := fun _ : Fin (limit.count n ctx.base) => ctx
  let balance := fun p : Bool × Pass k n body.depth =>
    p.2.work + if p.1 then 0 else last + slope * (size - p.2.state.vars[cursor].val)
  have tick : ∀ p : Bool × Pass k n body.depth, p.1 = false → ∀ i, balance (body.visit scope 0 p i) ≤ balance p + idle := by
    rintro ⟨live, x, w, peak⟩ h i
    change live = false at h
    subst live
    let out := (body.run ctx x).val
    change w + (0 + out.work) + (if out.next.isNone then 0 else
      last + slope * (size - out.state.vars[cursor].val)) ≤
      w + (last + slope * (size - x.vars[cursor].val)) + idle
    have hx := price x
    dsimp only at hx
    rw [show (body.run ctx x).val = out from rfl] at hx
    cases eq : out.next <;> simp only [eq, Option.isSome_none, Option.isNone_none,
      Option.isSome_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · omega
    · rcases hx with ⟨same, cheap⟩ | ⟨progress, bound⟩
      · rw [same]
        omega
      · have paid : out.work ≤ body.cost := (body.run ctx x).property
        have extra : body.cost ≤ idle + slope * stride := slope_paid _ _ _ pos
        change out.state.vars[cursor].val ≤ size at bound
        have drop := Nat.mul_le_mul_left slope
          (show stride + (size - out.state.vars[cursor].val) ≤ size - x.vars[cursor].val by omega)
        rw [Nat.mul_add] at drop
        omega
  have h := V.Scan.work_le false Prod.fst (body.visit scope 0) balance idle tick
    (false, ⟨s, 2, 0⟩) (limit.count n ctx.base)
  rw [Nat.min_self, Nat.mul_comm] at h
  refine Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h) ?_
  change 2 + (last + slope * (size - s.vars[cursor].val)) + idle * limit.count n ctx.base ≤
    2 + last + idle * limit.bound.eval size + slope * size
  have := Nat.mul_le_mul_left idle (show limit.count n ctx.base ≤ limit.bound.eval size from limit.paid n ctx.base)
  have := Nat.mul_le_mul_left slope (Nat.sub_le size s.vars[cursor].val)
  omega

end Indexed.Path
end V.Borrow
