import V.Cases
import V.Stack

namespace V

/-- The price is selected by the *returned* register, independently of the
    amount a caller must reserve before the result is known. -/
structure Receipt (c : Code) where
  cost : Cases
  exactCost : ∀ n x, c.work n x = cost.eval n (c.effect n x)

namespace Receipt

variable {a b : Code}

def normalize (r : Receipt a) : Receipt a :=
  ⟨r.cost.normalize, fun n x => by rw [Cases.eval_normalize, r.exactCost]⟩

def call (r : Receipt a) : Receipt (.call a) where
  cost := r.cost.map (.add (.lit 1))
  exactCost n x := by
    simp only [Code.work, Code.effect, r.exactCost, Cases.eval, Split.get_map, Cost.eval]

/-- An initial fixed charge may change the register arbitrarily. The suffix
    still certifies its own work by its output. -/
def prepend (r : Receipt b) (p : Cost) (fixed : ∀ n x, a.work n x = p.eval n) :
    Receipt (.seq a b) where
  cost := r.cost.map (.add p)
  exactCost n x := by
    simp only [Code.work, Code.effect, fixed, r.exactCost, Cases.eval, Split.get_map,
      Cost.eval, Function.comp_apply]

/-- A caller can recover the exact debit from any successful return, even
    with fewer frames than the uniform static bound. -/
theorem balance (r : Receipt a) {n frames x fuel y left : Nat}
    (run : a.runStack n frames x fuel = some (y, left)) :
    left + r.cost.eval n y = fuel := by
  have run := Code.runStack_success run
  rw [a.run_exact n x] at run
  split at run
  · cases run
    rw [← r.exactCost]
    omega
  · contradiction

end Receipt
end V
