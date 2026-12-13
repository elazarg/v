import V.IndexLoop
import V.ArrayExpr

namespace V.Borrow.Indexed

/-- A single evaluated word selects an initialized slot. Only the success
    block receives its index. Failure can update locals without array access. -/
structure Guard (k : Nat) where
  offset : Formula (Vector Word k)
  hit : Action k Fin
  miss : Action k (fun _ => Unit)

namespace Guard

variable {k n : Nat} (g : Guard k) (s : State k n)

def bound : Nat := g.offset.cost + 1 + max g.hit.cost g.miss.cost

def run : State k n × Nat :=
  let i := (g.offset.read s.vars).val
  let test := g.offset.cost + 1
  if h : i < n then
    (g.hit.run ⟨i, h⟩ s, test + g.hit.cost)
  else
    let fallback := g.miss.run () (n := 0) ⟨#v[], s.vars⟩
    ({s with vars := fallback.vars}, test + g.miss.cost)

theorem paid : (g.run s).2 ≤ g.bound := by
  by_cases h : (g.offset.read s.vars).val < n <;> simp [run, bound, h] <;> omega

/-- The offset is frozen before any assignments in the hit block. -/
theorem inBounds (ok : (g.offset.read s.vars).val < n) :
    g.run s = (g.hit.run ⟨_, ok⟩ s, g.offset.cost + 1 + g.hit.cost) := by
  simp [run, ok]

theorem outOfBounds (fail : n ≤ (g.offset.read s.vars).val) :
    (g.run s).1.data = s.data ∧ (g.run s).2 = g.offset.cost + 1 + g.miss.cost := by
  simp [run, Nat.not_lt.mpr fail]

end Guard
end V.Borrow.Indexed

namespace V.Borrow

/-- Like a counted traversal, this operation preserves length, capacity
    and any pre-existing spare slot. Its bound is independent of length. -/
def Tail.atIndex {k : Nat} {room r : Bool} (g : Indexed.Guard k)
    (rest : Tail k room r) : Tail k room r :=
  Tail.withIndices (.lit g.bound) g.run g.paid rest

end V.Borrow
