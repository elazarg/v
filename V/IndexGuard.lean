import V.IndexPath

namespace V.Borrow.Indexed

/-- A successful probe freezes its address before any edits to the frame. -/
def probeWord (n : Nat) (offset : Word) : Option (Fin n) :=
  if h : offset.val < n then some ⟨offset.val, h⟩ else none

/-- One standalone check, with the same cost and frame model as a visit. -/
abbrev Guard (k : Nat) := Path bounded k [] Cost

namespace Guard

variable {k : Nat} {m : List Domain}

/-- A standalone checked block has no visit counter, setup charge or successor. -/
def finish : Path bounded k m Cost :=
  ⟨.lit 0, 0, fun _ s => ⟨⟨s, none, 0⟩, Nat.le_refl _, 0⟩⟩

/-- Run a check on a single buffer, as in a compiled fixed edit. -/
def eval (g : Guard k) (b : Buffer) (args : Vector Word k) : Pass k b.data.size g.depth :=
  (Scan.once g).onDestination (b.capacity - b.data.size) ⟨b.data.toVector, args⟩

theorem paid (g : Guard k) (b : Buffer) (args : Vector Word k) :
    (g.eval b args).work ≤ g.cost.eval b.data.size :=
  (Scan.once g).onDestination_paid _ ⟨b.data.toVector, args⟩

end Guard
end V.Borrow.Indexed
