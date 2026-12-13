import V.Descent

namespace V.Borrow.Indexed

/-- The current position and the successors proven present on this path.
    An advance exits the path, discarding every binding. -/
structure Scope (dir : Direction) (m n : Nat) where
  cursor : Fin n
  successors : Fin m → Successor dir cursor

structure Path (dir : Direction) (k m : Nat) where
  cost : Nat
  run : {n : Nat} → (ctx : Scope dir m n) → State k n →
    {out : Step dir k n ctx.cursor // out.work ≤ cost}

namespace Path

variable {dir : Direction} {k m n : Nat}

private def charge {i : Fin n} {price ceiling : Nat} (amount : Nat)
    (out : {out : Step dir k n i // out.work ≤ price}) (h : amount + price ≤ ceiling) :
    {out : Step dir k n i // out.work ≤ ceiling} :=
  ⟨{ out.val with work := amount + out.val.work },
    Nat.le_trans (Nat.add_le_add_left out.property _) h⟩

def stop : Path dir k m :=
  ⟨1, fun _ s => ⟨⟨s, none, 1⟩, Nat.le_refl _⟩⟩

def advance (index : Fin m) : Path dir k m :=
  ⟨1, fun ctx s => ⟨⟨s, some (ctx.successors index), 1⟩, Nat.le_refl _⟩⟩

def step (op : Action k (Scope dir m)) (rest : Path dir k m) : Path dir k m :=
  ⟨op.cost + rest.cost, fun ctx s =>
    charge op.cost (rest.run ctx (op.run ctx s)) (Nat.le_refl _)⟩

def branch (test : Vector Word k → Word) (cost : Nat) (yes no : Path dir k m) : Path dir k m :=
  ⟨cost + 1 + max yes.cost no.cost, fun ctx s =>
    if (test s.vars).val != 0 then
      charge (cost + 1) (yes.run ctx s) (Nat.add_le_add_left (Nat.le_max_left ..) _)
    else
      charge (cost + 1) (no.run ctx s) (Nat.add_le_add_left (Nat.le_max_right ..) _)⟩

def probe (candidate : Candidate dir) (yes : Path dir k (m+1)) (no : Path dir k m) : Path dir k m :=
  ⟨candidate.cost + 1 + max yes.cost no.cost, fun ctx s =>
    match candidate.probe ctx.cursor with
    | none => charge (candidate.cost + 1) (no.run ctx s)
        (Nat.add_le_add_left (Nat.le_max_right ..) _)
    | some j =>
      let extended : Scope dir (m+1) _ := ⟨ctx.cursor, Fin.cases j ctx.successors⟩
      charge (candidate.cost + 1) (yes.run extended s)
        (Nat.add_le_add_left (Nat.le_max_left ..) _)⟩

def close (path : Path dir k 0) : Walk dir k :=
  ⟨path.cost, fun i s => path.run ⟨i, Fin.elim0⟩ s⟩

end Path
end V.Borrow.Indexed
