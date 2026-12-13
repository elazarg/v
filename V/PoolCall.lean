import V.PoolSyntax

namespace V

/-- A call's normal path follows result delivery. The other path is
    entered only on allocation refusal. A comparison selects by equality. -/
def Op.continuation (op : Op) (alternate : Bool) : List Op :=
  match op, alternate with
  | .branch _ _ yes _, false => yes
  | .branch _ _ _ no, true => no
  | .apply _ _ _ _ _ success _, false => success
  | .apply _ _ _ _ _ _ (some fallback), true
  | .invoke _ _ _ (some fallback) _, true
  | .stream _ _ _ _ (some fallback) _, true => fallback
  | _, _ => []

theorem Op.continuation_smaller {op child : Op} {alternate : Bool}
    (h : child ∈ op.continuation alternate) : sizeOf child < sizeOf op := by
  have smaller := List.sizeOf_lt_of_mem h
  cases op <;> cases alternate <;> (try cases ‹Option (List Op)›) <;>
    simp_all [continuation] <;> omega

/-- Static validation sees both branches, including untaken recovery. -/
def Op.children (op : Op) := op.continuation false ++ op.continuation true

theorem Op.child_smaller {op child : Op} (h : child ∈ op.children) :
    sizeOf child < sizeOf op := by
  rcases List.mem_append.mp h with h | h <;> exact continuation_smaller h

/-- Static linking checks literal ranges and arity even on untaken paths. -/
def PoolArg.literalOrZero : PoolArg → Nat
  | .lit n => n
  | .word _ => 0

/-- Each live argument requires one read before the loan starts. -/
def PoolArg.readCost : PoolArg → Nat
  | .lit _ => 0
  | .word _ => 1

def PoolExpr.cost : PoolExpr → Nat
  | .lit _ | .var _ | .length _ => 1
  | .div value _ => value.cost + 2
  | .min left right => left.cost + right.cost + 1

end V
