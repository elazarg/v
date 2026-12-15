import V.WordExpr

/- The controller IR has no source identifiers in operations. A pure call can
   see only words. An edit has one writable region. Only the router can pick
   a region, lend it to an edit and return the pair under an exit tag. -/
namespace RV32
open V

/-- An element denotes a saved address in a live probe or scan. Its
    binding depth is independent of the word used to obtain the address. -/
inductive Place where
  | slot (i : Nat)
  | element (depth : Nat)
  deriving Repr, Inhabited

inductive Term where
  | lit (value : Word)
  | read (fromPlace : Place)
  | bin (op : Bin) (x y : Term)
  | cmp (op : Cmp) (x y : Term)
  | choose (c x y : Term)
  | min (x y : Term)
  | call (fn : Nat) (args : List Term)
  deriving Repr, Inhabited

inductive Extent where
  | all
  | limit (maxVisits : Term)
  | divided (divisor : Nat)
  deriving Repr, Inhabited

inductive Stmt where
  | assign (dest : Place) (value : Term)
  | branch (test : Term) (yes no : List Stmt)
  | probe (offset : Term) (yes no : List Stmt)
  | scan (reverse : Bool) (extent : Extent) (body : List Stmt)
  | mac (item factor carry : Place)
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
