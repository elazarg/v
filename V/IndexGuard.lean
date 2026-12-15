import V.IndexPath

namespace V.Borrow.Indexed

/-- A successful probe freezes its address before any edits to the frame. -/
def probeWord (n : Nat) (offset : Word) : Option (Fin n) :=
  if h : offset.val < n then some ⟨offset.val, h⟩ else none

/-- A standalone checked block runs one scoped path with a free exit.
    There is no visit counter, setup charge or successor. -/
abbrev Guard (k : Nat) := Path bounded k []

namespace Guard

variable {k n : Nat} {m : List Domain}

def finish : Path bounded k m := ⟨0, fun _ s => ⟨⟨s, none, 0⟩, Nat.le_refl _⟩⟩

def eval (g : Guard k) (s : State k n) : State k n × Nat :=
  let out := (g.run ⟨[], fun i => Fin.elim0 i⟩ s).val
  (out.state, out.work)

theorem paid (g : Guard k) (s : State k n) : (eval g s).2 ≤ g.cost :=
  (g.run ⟨[], fun i => Fin.elim0 i⟩ s).property

end Guard
end V.Borrow.Indexed

namespace V.Borrow

def Tail.atIndex {k : Nat} {room r : Bool} (g : Indexed.Guard k)
    (rest : Tail k room r) : Tail k room r :=
  Tail.withIndices (.lit g.cost) (Indexed.Guard.eval g) (Indexed.Guard.paid g) rest

end V.Borrow
