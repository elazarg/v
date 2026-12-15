import V.WordExpr

/- The controller IR has no source identifiers in operations. A pure call can
   see only words. An edit has one writable region. Only the router can pick
   a region, lend it to an edit and return the pair under an exit tag. -/
namespace RV32
open V

inductive Term where
  | lit (value : Word)
  | slot (i : Nat)
  | bin (op : Bin) (x y : Term)
  | cmp (op : Cmp) (x y : Term)
  | choose (c x y : Term)
  | min (x y : Term)
  | call (fn : Nat) (args : List Term)
  deriving Repr, Inhabited

/-- An address is the index saved on entry to the hit arm of a probe.
    Its depth distinguishes nested probes even if the offset word changes. -/
inductive Stmt where
  | assign (i : Nat) (value : Term)
  | branch (test : Term) (yes no : List Stmt)
  | probe (depth : Nat) (offset : Term) (yes no : List Stmt)
  | load (depth dest : Nat)
  | store (depth : Nat) (value : Term)
  | ret (value : Term)
  deriving Repr, Inhabited

structure Kernel where
  source : String
  arity : Nat
  slots : Nat
  body : List Stmt
  /-- Abstract body allowance at the two possible buffer lengths. -/
  steps : Nat × Nat
  deriving Repr, Inhabited

inductive Side where
  | state | output
  deriving Repr, BEq, Inhabited

inductive Tag where
  | read | write | reject | endSession
  deriving Repr, BEq, Inhabited

def Tag.name : Tag → String
  | .read => "Read" | .write => "Write" | .reject => "Reject" | .endSession => "End"

def Tag.code : Tag → Nat
  | .read => 0 | .write => 1 | .reject => 2 | .endSession => 3

inductive Route where
  | bind (value : Term) (next : Route)
  | lend (side : Side) (fn : Nat) (args : List Term) (bindResult : Bool) (next : Route)
  | branch (test : Term) (yes no : Route)
  | exit (tag : Tag)
  deriving Repr, Inhabited

structure Image where
  source : String
  words : Array Kernel
  edits : Array Kernel
  router : Route
  width : Nat
  grant : Nat
  frames : Nat
  cells : Nat
  deriving Repr, Inhabited

structure Snapshot where
  state : Array Word
  output : Array Word
  deriving Repr, BEq, Inhabited

end RV32
