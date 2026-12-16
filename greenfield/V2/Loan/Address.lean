import V2.Loan.Machine

/-!
# Rechecking positional evidence

A binding records the input and group width that bounded a word. These
checks run after lowering and inlining. A call starts from an empty list.
-/
namespace V2.Loan

structure Binding where
  name : String
  src : Input
  width : Nat := 1
  deriving DecidableEq

abbrev Bounds := List Binding

def free (g : Bounds) (x : String) : Bool := g.all fun b => b.name != x

def Index.valid (g : Bounds) (src : Input) : Index → Bool
  | .zero => g.any (·.src == src)
  | .checked x => g.any fun b => b.src == src && b.name == x
  | .derived fromSrc x a => fromSrc == src && g.contains ⟨x,src,a.width⟩

def Action.valid (g : Bounds) : Action → Bool
  | .assign x _ => free g x
  | .load x src i => free g x && i.valid g src
  | .store i _ => i.valid g .target
  | .swap i j => i.valid g .target && j.valid g .target
  | _ => true

def Test.allowed (g : Bounds) : Test → Bool
  | .index x .. => free g x
  | _ => true

def Test.bindings (g : Bounds) : Test → Bounds
  | .index x _ src _ => ⟨x,src,1⟩ :: g
  | _ => g

def Loop.allowed (g : Bounds) (l : Loop) : Bool :=
  match l.mode with
  | .each x .. | .forward x _ | .reverse x | .walk _ x => free g x
  | _ => true

def Loop.bindings (g : Bounds) (l : Loop) : Bounds :=
  match l.mode with
  | .forward x width => ⟨x,l.src,width⟩ :: g
  | .reverse x | .walk _ x => ⟨x,l.src,1⟩ :: g
  | _ => g

def Call.allowed (g : Bounds) (c : Call) : Bool :=
  c.finish.all (Index.valid g .target) && c.result.all (free g)

end V2.Loan
