import V.PoolSyntax

namespace V

def IndexStmt.mapExpressions (f : Expr → Except String Expr) :
    IndexStmt → Except String IndexStmt
  | .store array index value => return .store array index (← f value)
  | .set name value => return .set name (← f value)
  | .call fn array args dest => return .call fn array (← args.mapM f) dest
  | stmt@(.load ..) | stmt@(.swap ..) => pure stmt

private def PathStmt.mapExpressions (f : Expr → Except String Expr)
    (probe : Probe → Except String Probe) : PathStmt Probe Next → Except String (PathStmt Probe Next)
  | .step stmt rest => return .step (← stmt.mapExpressions f) (← rest.mapExpressions f probe)
  | .branch test yes no rest =>
      return .branch (← f test) (← yes.mapExpressions f probe) (← no.mapExpressions f probe)
        (← rest.mapExpressions f probe)
  | .probe name index yes no rest =>
      return .probe name (← probe index) (← yes.mapExpressions f probe) (← no.mapExpressions f probe)
        (← rest.mapExpressions f probe)
  | .nested limit body rest =>
      return .nested limit (← body.mapExpressions f probe) (← rest.mapExpressions f probe)
  | stmt@.done | stmt@(.next ..) | stmt@.stop => pure stmt

private def mapProbe (f : Expr → Except String Expr) (probe : Expr × String) :
    Except String (Expr × String) := do
  return (← f probe.1, probe.2)

def ArrayStmt.mapExpressions (f : Expr → Except String Expr) :
    ArrayStmt → Except String ArrayStmt
  | .commit array fields => return .commit array (← fields.mapM f)
  | .guardEq word value result => return .guardEq word value (← result.mapM f)
  | .branch test yes no =>
      return .branch (← f test) (← yes.mapM (mapExpressions f)) (← no.mapM (mapExpressions f))
  | .ifLength array limit below full =>
      return .ifLength array limit (← below.mapM (mapExpressions f)) (← full.mapM (mapExpressions f))
  | .each item array body reverse limit =>
      return .each item array (← body.mapM (mapExpressions f)) reverse limit
  | .drain x left y right predicate item body =>
      return .drain x left y right (← f predicate) item (← body.mapM (mapExpressions f))
  | .set name value => return .set name (← f value)
  | .call fn array args dest => return .call fn array (← args.mapM f) dest
  | .tryCall fn array args dest => return .tryCall fn array (← args.mapM f) dest
  | .emit array value condition => return .emit array (← f value) condition
  | .forward fn array args => return .forward fn array (← args.mapM f)
  | .ret value => return .ret (← value.mapM f)
  | .partition item array predicate dest => return .partition item array (← f predicate) dest
  | .indexed cursor array divisor body =>
      return .indexed cursor array divisor (← body.mapM (IndexStmt.mapExpressions f))
  | .bounded limit body => return .bounded limit (← body.mapExpressions f (mapProbe f))
  | .descend cursor array body => return .descend cursor array (← body.mapExpressions f pure)
  | .ascend cursor array body => return .ascend cursor array (← body.mapExpressions f pure)
  | .prefixes cursor array body fn =>
      return .prefixes cursor array (← body.mapM (IndexStmt.mapExpressions f)) fn
  | .atIndex cursor array offset hit miss =>
      return .atIndex cursor array (← f offset) (← hit.mapExpressions f (mapProbe f))
        (← miss.mapExpressions f (mapProbe f))
  | .push name value => return .push name (← f value)
  | stmt@(.reserve ..) | stmt@(.mac ..) => pure stmt

/-- Transform the executable expressions in an array routine. -/
def ArrayFn.mapExpressions (f : Expr → Except String Expr) (fn : ArrayFn) : Except String ArrayFn := do
  let locals ← fn.locals.mapM fun (name, value) => return (name, ← f value)
  return { fn with locals, body := ← fn.body.mapM (ArrayStmt.mapExpressions f) }

private def OwnStmt.mapExpressions (f : Expr → Except String Expr) :
    OwnStmt → Except String OwnStmt
  | .word name expr => return .word name (← f expr)
  | .branch test yes no =>
      return .branch (← f test) (← yes.mapM (mapExpressions f)) (← no.mapM (mapExpressions f))
  | .scratch body refused =>
      return .scratch (← body.mapM (mapExpressions f)) (← refused.mapM (mapExpressions f))
  | .advance item edit => return .advance item (← f edit)
  | .focus right body => return .focus right (← body.mapM (mapExpressions f))
  | .cases side arms => do
      let arms ← arms.mapM fun arm => return (arm.1, ← arm.2.mapM (mapExpressions f))
      return .cases side arms
  | .borrowThen path fn args dest yes no =>
      return .borrowThen path fn args dest (← yes.mapM (mapExpressions f)) (← no.mapM (mapExpressions f))
  | stmt@(.owners ..) | stmt@(.checkpoint ..) | stmt@(.save ..) | stmt@(.take ..) | stmt@(.commit ..) | stmt@.start
  | stmt@(.reserve ..) | stmt@(.trim ..) | stmt@(.fill ..) | stmt@.cancel | stmt@(.wrap ..)
  | stmt@(.call ..) | stmt@(.borrow ..) | stmt@(.borrowInto ..) | stmt@(.reorder ..) => pure stmt
decreasing_by
  all_goals decreasing_tactic
  have := List.sizeOf_lt_of_mem ‹arm ∈ arms›
  cases arm
  simp_all
  omega

/-- Transform the executable expressions in an ownership routine. -/
def OwnFn.mapExpressions (f : Expr → Except String Expr) (fn : OwnFn) : Except String OwnFn := do
  return { fn with body := ← fn.body.mapM (OwnStmt.mapExpressions f) }

/-- The parser collects leading bare names provisionally. Only the
    visible signature determines where the word arguments begin. -/
private def splitArgs (readers : String → Option Nat) (fn : String)
    (names : List String) (args : List Expr) : List String × List Expr :=
  match readers fn with
  | none => (names, args)
  | some n => (names.take n, (names.drop n).map Expr.var ++ args)

mutual
  /-- Link each child with its own diagnostic site. Site lookup is deferred
      until an error, so successful linking never indexes into a list. -/
  def Op.mapExpressions (f : Expr → Except String Expr) (readers : String → Option Nat) (op : Op) :
      Except (OpSite → String) Op := do
    let resolve := fun e => (f e).mapError fun msg site => site.addContext op msg
    match op with
    | .word name value => return .word name (← resolve value)
    | .assign name value => return .assign name (← resolve value)
    | .branch test yes no =>
      return .branch (← resolve test) (← mapBlock f readers 0 yes) (← mapBlock f readers yes.length no)
    | .apply fn target inputs args delivery success none =>
      let (inputs, args) := splitArgs readers fn inputs args
      return .apply fn target inputs (← args.mapM resolve) delivery (← mapBlock f readers 0 success) none
    | .apply fn target inputs args delivery success (some fallback) =>
      let (inputs, args) := splitArgs readers fn inputs args
      return .apply fn target inputs (← args.mapM resolve) delivery (← mapBlock f readers 0 success)
        (some (← mapBlock f readers success.length fallback))
    | .bindOwner dest fn source args => return .bindOwner dest fn source (← args.mapM resolve)
    | .push name value => return .push name (← resolve value)
    | .draw .. | .release .. | .burn .. | .queue .. | .array .. | .pop .. | .read ..
    | .write .. | .muladd .. | .move .. | .drop .. | .spawn .. | .spawnFrom ..
    | .grant .. | .dispatch .. | .cancel .. => return op

  private def Op.mapBlock (f : Expr → Except String Expr) (readers : String → Option Nat) (offset : Nat) :
      List Op → Except (OpSite → String) (List Op)
    | [] => pure []
    | child :: rest => do
      let linked ← (child.mapExpressions f readers).mapError fun render site =>
        render (site.children[offset]?.getD default)
      return linked :: (← mapBlock f readers (offset + 1) rest)
end

end V
