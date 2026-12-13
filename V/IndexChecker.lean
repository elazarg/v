import V.IndexGuard
import V.DescentPath

namespace V.Borrow

private def checkCursor (f : ArrayFn) (cursor : String) : Except String Unit := do
  if cursor == f.array || f.params.contains cursor then
    throw s!"index cursor '{cursor}' shadows a parameter"

/-- All indexed blocks use identical word operations. Only the evidence
    required to bind an address depends on the kind of traversal. -/
private def instruction {scope : Nat → Type} (f : ArrayFn)
    (resolve : IndexExpr → Except String (Indexed.Location scope))
    (op : IndexStmt) : Except String (Indexed.Action f.params.length scope) := do
  let address := fun (operation : String) array expr => do
    checkArray f array
    let a ← resolve expr
    if !f.traceIndex then return a
    -- Observe only an evaluated address, including same-value writes.
    return { a with read := fun i =>
      let j := a.read i
      dbg_trace "{operation} {j.val}"
      j }
  match op with
  | .load array idx dest =>
    return .load (← address "load" array idx) (← wordIndex f dest)
  | .store array idx value =>
    let v ← formula (param f) value
    return .store (← address "store" array idx) v.read v.cost
  | .swap left i right j =>
    return .swap (← address "swap-left" left i) (← address "swap-right" right j)
  | .set name value =>
    let v ← formula (param f) value
    return .assign (← wordIndex f name) v.read v.cost

private def compileBlock {scope : Nat → Type} (f : ArrayFn)
    (resolve : IndexExpr → Except String (Indexed.Location scope)) (body : List IndexStmt) :
    Except String (Indexed.Action f.params.length scope) := do
  let mut block := Indexed.Action.skip
  for stmt in body do
    block := block.seq (← instruction f resolve stmt)
  return block

def compileIndexed (f : ArrayFn) (cursor : String) (d : Nat) (pos : 0 < d)
    (body : List IndexStmt) : Except String (Indexed.Block f.params.length d) := do
  checkCursor f cursor
  compileBlock f (Indexed.compileAddress cursor f.array d pos) body

def compileGuard (f : ArrayFn) (cursor : String) (offset : Expr) (hit miss : List IndexStmt) :
    Except String (Indexed.Guard f.params.length) := do
  checkCursor f cursor
  let address : IndexExpr → Except String (Indexed.Location Fin) := fun expr => do
    if let .var name := expr then
      if name == cursor then return ⟨1, fun i => i⟩
    throw s!"checked address must be '{cursor}'"
  let noAddress := fun _ => Except.error "no checked address in the else arm"
  return ⟨← formula (param f) offset, ← compileBlock f address hit, ← compileBlock f noAddress miss⟩

private def successorIndex (names : List String) (name : String) :
    Except String (Fin names.length) :=
  let index := names.idxOf name
  if h : index < names.length then .ok ⟨index, h⟩
  else .error s!"'{name}' is not a successor checked on this path"

private def scopedAddress (dir : Indexed.Direction) (cursor : String) (names : List String) :
    IndexExpr → Except String (Indexed.Location (Indexed.Scope dir names.length))
  | .var name => do
    if name == cursor then return ⟨1, fun ctx => ctx.cursor⟩
    let index ← successorIndex names name
    return ⟨1, fun ctx => (ctx.successors index).val⟩
  | _ => .error "a path address must be the cursor or a name bound by 'if index'"

private def compileProbe (cursor array : String) (expr : IndexExpr) :
    (dir : Indexed.Direction) → Except String (Indexed.Candidate dir)
  | .down => Indexed.compileCandidate cursor array expr
  | .up => Indexed.compileParent cursor expr

private def compilePath (dir : Indexed.Direction) (f : ArrayFn) (cursor : String) (names : List String) :
    DescentStmt → Except String (Indexed.Path dir f.params.length names.length)
  | .stop => .ok .stop
  | .next name => do return .advance (← successorIndex names name)
  | .step op rest => do
    let act ← instruction f (scopedAddress dir cursor names) op
    return .step act (← compilePath dir f cursor names rest)
  | .branch test yes no => do
    let v ← formula (param f) test
    return .branch v.read v.cost (← compilePath dir f cursor names yes) (← compilePath dir f cursor names no)
  | .probe name index yes no => do
    checkCursor f name
    if cursor == name || names.contains name then throw s!"index '{name}' shadows an existing index"
    let probe ← compileProbe cursor f.array index dir
    return .probe probe (← compilePath dir f cursor (name :: names) yes) (← compilePath dir f cursor names no)

def compileDescent (f : ArrayFn) (cursor : String) (body : DescentStmt) :
    Except String (Indexed.Descent f.params.length) := do
  checkCursor f cursor
  return (← compilePath .down f cursor [] body).close

def compileAscent (f : ArrayFn) (cursor : String) (body : DescentStmt) :
    Except String (Indexed.Ascent f.params.length) := do
  checkCursor f cursor
  return (← compilePath .up f cursor [] body).close

end V.Borrow
