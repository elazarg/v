import V.Refusal
import V.Allocator
import V.Credit

namespace V.Pool

/-- Sufficient resources for a single owning call on these inputs.
    The linked path can succeed with less. -/
structure CallAllowance where
  grant : Nat
  freeCells : Nat
  frames : Nat

def CallAllowance.withReads (a : CallAllowance) (reads : Nat) : CallAllowance :=
  {a with grant := reads + a.grant}

/-- The part of a reserved charge returned at execution. Dispatch and calls
    through an interface may return more than the guaranteed refund. -/
structure Settlement (bound : Nat) where
  message : String
  extra : Nat
  spent : Nat
  accounted : spent + extra = bound
  /-- Read, pop and dispatch can produce a scalar without binding a handle. -/
  scalar : Option Nat := none

/-- A transition consumes one entire store and returns its exclusive successor.
    The two columns are the sources and destinations of all credits involved.
    Frame supply is checked again when admitting the transition. -/
structure Transfer (before : Store) where
  after : Store
  need : Nat
  give : Nat
  work : Nat
  draw : Nat := 0
  release : Nat := 0
  burn : Nat := 0
  frames : Nat := 0
  allowance : Option CallAllowance := none
  scratch : Nat := 0
  full : Bool := false
  refusal : Refusal := .full
  result : Option Word := none
  settle : Unit → Settlement work
  balance : before.held + need + draw = after.held + give + work + release + burn

/-- Only the liquid transfer is shared with an ownership receipt. The
    enclosing pool accounts separately for host draws, releases and burns.
    Settlement savings belong to the audit and cannot fund a later gate. -/
def Transfer.credit {s : Store} (t : Transfer s) : Owned.Credit := ⟨t.need, t.give⟩

end V.Pool
