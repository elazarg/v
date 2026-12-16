import V.Linear

namespace V.Linear

/-- A structural operation moves existing owners without spending steps
    or changing their combined length and potential. Dispatch is separate. -/
abbrev Routing (k : Nat) (a b : Port) :=
  { step : TotalBody k a b // Potential.Valid (a := a) (b := b) step.val (.const 0) (.const 0) }

theorem Potential.Stock.add_comm (x y : Potential.Stock) : x.add y = y.add x := by
  simp [add, Nat.add_comm]

end V.Linear
