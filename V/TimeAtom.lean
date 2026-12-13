import V.LinearBound

namespace V.Linear

/-- A variable in a quadratic time bound. Capacity counts all cells
    of the incoming ownership context except its first header. -/
inductive Atom (k : Nat) where
  | capacity
  | param (i : Fin k)
  deriving DecidableEq

def Atom.eval (a : Atom k) (c : Nat) (xs : Vector Word k) : Nat :=
  match a with
  | .capacity => c
  | .param i => xs[i.val].val

theorem Atom.mono (a : Atom k) (xs : Vector Word k) (h : c ≤ d) :
    a.eval c xs ≤ a.eval d xs := by
  cases a <;> simp [eval, h]

abbrev Cross (k : Nat) := Atom k × Atom k
abbrev Terms (k : Nat) := List (Cross k × Nat)

def Terms.eval (ts : Terms k) (c : Nat) (xs : Vector Word k) :=
  ts.foldr (fun t acc => t.2 * t.1.1.eval c xs * t.1.2.eval c xs + acc) 0

theorem Terms.mono (ts : Terms k) (xs : Vector Word k) (h : c ≤ d) :
    eval ts c xs ≤ eval ts d xs := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (t.1.1.mono xs h))
      (t.1.2.mono xs h)) ih

end V.Linear
