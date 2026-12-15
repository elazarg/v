import V.PoolSyntax

namespace V

private def IndexStmt.mapExpressions (f : Expr → Except String Expr) :
    IndexStmt → Except String IndexStmt
  | .store array index value => return .store array index (← f value)
  | .set name value => return .set name (← f value)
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

private def ArrayStmt.mapExpressions (f : Expr → Except String Expr) :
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
  | stmt@(.reserve ..) | stmt@(.mac ..) | stmt@(.push ..) => pure stmt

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
  | stmt@(.checkpoint ..) | stmt@(.save ..) | stmt@(.take ..) | stmt@(.commit ..) | stmt@.start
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

/-- Transform the executable expressions in a pool command and its continuations. -/
def Op.mapExpressions (f : Expr → Except String Expr) : Op → Except String Op
  | .word name value => return .word name (← f value)
  | .assign name value => return .assign name (← f value)
  | .branch test yes no =>
      return .branch (← f test) (← yes.mapM (mapExpressions f)) (← no.mapM (mapExpressions f))
  | .apply fn target inputs args delivery success none =>
      return .apply fn target inputs (← args.mapM f) delivery (← success.mapM (mapExpressions f)) none
  | .apply fn target inputs args delivery success (some fallback) =>
      return .apply fn target inputs (← args.mapM f) delivery (← success.mapM (mapExpressions f))
        (some (← fallback.mapM (mapExpressions f)))
  | .bindOwner dest fn source args => return .bindOwner dest fn source (← args.mapM f)
  | op@(.draw ..) | op@(.release ..) | op@(.burn ..) | op@(.queue ..) | op@(.array ..)
  | op@(.push ..) | op@(.pop ..) | op@(.read ..) | op@(.write ..) | op@(.muladd ..)
  | op@(.move ..) | op@(.drop ..) | op@(.spawn ..) | op@(.spawnFrom ..)
  | op@(.grant ..) | op@(.dispatch ..) | op@(.cancel ..) => pure op

end V
