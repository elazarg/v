import V.IndexLoop
import V.ArrayExpr

namespace V.Borrow.Indexed

/-- A successful probe freezes its address before any edits to the frame. -/
def probeWord (n : Nat) (offset : Word) : Option (Fin n) :=
  if h : offset.val < n then some ⟨offset.val, h⟩ else none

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
  let test := g.offset.cost + 1
  match probeWord n (g.offset.read s.vars) with
  | some i => (g.hit.run i s, test + g.hit.cost)
  | none =>
    let fallback := g.miss.run () (n := 0) ⟨#v[], s.vars⟩
    ({s with vars := fallback.vars}, test + g.miss.cost)

theorem paid : (g.run s).2 ≤ g.bound := by
  by_cases h : (g.offset.read s.vars).val < n <;> simp [run, probeWord, bound, h] <;> omega

/-- The offset is frozen before any assignments in the hit block. -/
theorem inBounds (ok : (g.offset.read s.vars).val < n) :
    g.run s = (g.hit.run ⟨_, ok⟩ s, g.offset.cost + 1 + g.hit.cost) := by
  simp [run, probeWord, ok]

theorem outOfBounds (fail : n ≤ (g.offset.read s.vars).val) :
    (g.run s).1.data = s.data ∧ (g.run s).2 = g.offset.cost + 1 + g.miss.cost := by
  simp [run, probeWord, Nat.not_lt.mpr fail]

end Guard
end V.Borrow.Indexed

namespace V.Borrow

/-- Like a counted traversal, this operation preserves length, capacity
    and any pre-existing spare slot. Its bound is independent of length. -/
def Tail.atIndex {k : Nat} {room r : Bool} (g : Indexed.Guard k)
    (rest : Tail k room r) : Tail k room r :=
  Tail.withIndices (.lit g.bound) g.run g.paid rest

end V.Borrow
