import V.Core

namespace V.Symbolic

abbrev Frame (k : Nat) := Vector Word k
abbrev Check := StateT Nat (Except String)

def workLimit := 65536

/-- Symbolic execution is demanded only by an exact contract. Bound both
    branching work and expansion through assignments and helper calls. -/
def spend : Check Unit := do
  let n + 1 ← get | throw "exact result proof exceeded symbolic work limit"
  set n

def inspect : WordTerm k → Check Unit
  | .lit _ | .arg _ => spend
  | .bin _ a b | .cmp _ a b | .minimum a b => do spend; inspect a; inspect b
  | .choose c a b => do spend; inspect c; inspect a; inspect b

abbrev Evidence (f : Frame k → Word) :=
  { t : WordTerm k // ∀ xs, t.eval xs = f xs }

abbrev Explain (f : Frame k → Word) := Check (Evidence f)

def prove (t : WordTerm k) (valid : ∀ xs, t.eval xs = f xs) : Explain f := do
  inspect t
  return ⟨t, valid⟩

def vars (k : Nat) : Vector (WordTerm k) k := Vector.ofFn WordTerm.arg

@[simp] theorem eval_vars (xs : Frame k) : (vars k).map (WordTerm.eval xs) = xs := by
  ext
  simp [vars, WordTerm.eval]

theorem map_cast (v : Vector α k) (h : k = j) (f : α → β) :
    (v.cast h).map f = (v.map f).cast h := by subst j; rfl

/-- The lowering carries runtime code. Symbolic state is constructed
    separately from resolved source only for exact declarations. -/
structure Change (k j : Nat) where
  code : Core.Code (Frame k) (Frame j)

def Change.identity (k : Nat) : Change k k := ⟨.pure id 0⟩

def Change.seq (a : Change k j) (b : Change j m) : Change k m :=
  ⟨a.code.seq b.code⟩

structure Test (k : Nat) where
  code : Core.Code (Frame k) Bool

structure Visit (k : Nat) where
  code : Core.Code (Frame k) (Frame k × Bool)

def Visit.exit (b : Bool) : Visit k := ⟨.pure (·, b) 1⟩

def Visit.prepend (a : Change k k) (v : Visit k) : Visit k := ⟨a.code.seq v.code⟩

def Visit.branch (c : Test k) (a b : Visit k) : Visit k := ⟨.branch c.code a.code b.code⟩

def Visit.loop (n : Nat) (v : Visit k) : Change k k := ⟨.loop n v.code⟩

end V.Symbolic
