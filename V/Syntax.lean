import Std

namespace V

/-- A nonnegative polynomial in size and bit lengths of shifted sizes. -/
inductive Cost where
  | lit (k : Nat)
  | param
  | bits (offset : Nat)
  | add (a b : Cost)
  | mul (a b : Cost)
  deriving Repr, Inhabited

def Cost.eval : Cost → Nat → Nat
  | .lit k, _ => k
  | .param, n => n
  | .bits k, n => Nat.log2 (n + k) + 1
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n

inductive Contract where
  | infer
  | exact (c : Cost)
  | atMost (c : Cost)
  | exactCases (z p : Cost)
  | atMostCases (z p : Cost)
  deriving Repr, Inhabited

/-- The mutable register is a natural number. Calls inherit the parameter n. -/
inductive Cmd where
  | inc
  | dec
  | call (name : String)
  | repeatN (body : Cmd)
  | ifZero (z p : Cmd)
  | seq (a b : Cmd)
  | skip
  deriving Repr, Inhabited

structure Decl where
  name : String
  contract : Contract
  body : Cmd
  frames : Option Nat := none
  spent : Option (Cost × Cost) := none
  deriving Repr, Inhabited

end V
