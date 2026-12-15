import V.IndexPath

namespace V.Borrow

/-- Unspent potential can pay for work above the per-visit allowance. -/
theorem Traversal.potential_paid {σ : Type} {step : Traversal.Step σ}
    (potential : σ → Nat) (rate : Nat)
    (price : ∀ s t c, step s = some (t, c) → c + potential t ≤ rate + potential s)
    (s : σ) (work left : Nat) :
    (Traversal.run step s work left).2 ≤ work + rate * left + potential s := by
  induction left generalizing s work with
  | zero => simp [Traversal.run]
  | succ left ih =>
    rw [Traversal.run, Nat.mul_succ]
    split
    · omega
    · apply Nat.le_trans (ih ..)
      have := price _ _ _ ‹_›
      omega

namespace Indexed.Path

/-- Each continuing visit receives the idle allowance. A stride pays the
    remaining peak charge, rounded up per unit of cursor progress. -/
def amortizedCost (peak : Nat) (limit : Limit) (stride idle last : Nat) : Cost :=
  .add (.add (.lit (2 + last)) (.mul (.lit idle) limit.bound))
    (.mul (.lit ((peak - idle + stride - 1) / stride)) .param)

private theorem slope_paid (peak stride idle : Nat) (pos : 0 < stride) :
    peak ≤ idle + ((peak - idle + stride - 1) / stride) * stride := by
  rw [Nat.mul_comm]
  have := Nat.mod_add_div (peak - idle + stride - 1) stride
  have := Nat.mod_lt (peak - idle + stride - 1) pos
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
  let reserve := fun p : Bool × State k n × Fin (body.depth + 1) =>
    if p.1 then last + slope * (size - p.2.1.vars[cursor].val) else 0
  unfold scan
  refine Nat.le_trans (Traversal.potential_paid reserve idle ?_ (true, s, 0) 2
    (limit.count n ctx.base)) ?_
  · rintro ⟨_ | _, x, peak⟩ t c h
    · contradiction
    · let out := (body.run ctx x).val
      change some ((out.next.isSome, out.state, max peak (body.run ctx x).peak), out.work) = some (t, c) at h
      cases Option.some.inj h
      have hx := price x
      dsimp only at hx
      rw [show (body.run ctx x).val = out from rfl] at hx
      cases eq : out.next.isSome <;> simp only [eq, reserve, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hx ⊢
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
  · change 2 + idle * limit.count n ctx.base + (last + slope * (size - s.vars[cursor].val)) ≤
      2 + last + idle * limit.bound.eval size + slope * size
    have := Nat.mul_le_mul_left idle (show limit.count n ctx.base ≤ limit.bound.eval size from limit.paid n ctx.base)
    have := Nat.mul_le_mul_left slope (Nat.sub_le size s.vars[cursor].val)
    omega

end Indexed.Path
end V.Borrow
