import V.IndexGuard
import V.ArrayExpr

namespace V.Borrow

private def checkCursor (f : ArrayFn) (cursor : String) : Except String Unit := do
  checkBinder f "index cursor" cursor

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

/-- The compiler for a path is independent of the traversal driver.
    A driver supplies the available addresses, probes and resume evidence. -/
private structure PathRules (r : Indexed.Rule) (k : Nat) (P N : Type) where
  cursor : Option String
  allowBreak : Bool := true
  address : (names : List String) → IndexExpr →
    Except String (Indexed.Location (Indexed.Scope r names.length))
  probe : P → Except String (Indexed.Probe r k)
  advance : (names : List String) → N → Except String (Indexed.Path r k names.length)

/-- Is the enclosing continuation reachable? Check this before lowering so
    two terminating arms cannot hide an invalid or unpriced suffix. -/
private def fallsThrough : PathStmt P N → Except String Bool
  | .done => return true
  | .stop | .next _ => return false
  | .step _ rest => fallsThrough rest
  | .branch _ yes no rest | .probe _ _ yes no rest => do
    let left ← fallsThrough yes
    let right ← fallsThrough no
    if left || right then fallsThrough rest
    else
      let .done := rest | throw "unreachable statement after both arms leave the visit"
      return false

/-- Compile the shared tail once in the original scope. Only fallthrough
    uses it. A terminating arm supplies its own path and price instead.
    The missing-decision error is relevant only if a path reaches it. -/
private def compilePath (f : ArrayFn) (rules : PathRules r f.params.length P N) (names : List String)
    (tail : Except String (Indexed.Path r f.params.length names.length)) :
    PathStmt P N → Except String (Indexed.Path r f.params.length names.length)
  | .done => tail
  | .stop => if rules.allowBreak then .ok .stop else .error "'break' requires an enclosing traversal"
  | .next target => rules.advance names target
  | .step op rest => do
    let act ← instruction f (rules.address names) op
    return .step act (← compilePath f rules names tail rest)
  | .branch test yes no rest => do
    let v ← formula (param f) test
    let join := compilePath f rules names tail rest
    return .branch v.read v.cost (← compilePath f rules names join yes)
      (← compilePath f rules names join no)
  | .probe name index yes no rest => do
    checkCursor f name
    if rules.cursor == some name || names.contains name then
      throw s!"index '{name}' shadows an existing index"
    let probe ← rules.probe index
    let join := compilePath f rules names tail rest
    return .probe probe (← compilePath f rules (name :: names) (join.map Indexed.Path.weaken) yes)
      (← compilePath f rules names join no)

private def compileVisit (f : ArrayFn) (rules : PathRules r f.params.length P N)
    (body : PathStmt P N) : Except String (Indexed.Path r f.params.length 0) := do
  discard <| fallsThrough body
  compilePath f rules [] (.error "each visit must end in 'next' or 'break'") body

private def binding (names : List String) (name kind : String) : Except String (Fin names.length) :=
  let index := names.idxOf name
  if h : index < names.length then .ok ⟨index, h⟩
  else .error s!"'{name}' is not {kind} checked on this path"

private def compileProbe (cursor array : String) (expr : IndexExpr) :
    (dir : Indexed.Direction) → Except String (Indexed.Candidate dir)
  | .down => Indexed.compileCandidate cursor array expr
  | .up => Indexed.compileParent cursor expr

private def treeRules (dir : Indexed.Direction) (f : ArrayFn) (cursor : String) :
    PathRules (Indexed.tree dir) f.params.length IndexExpr String where
  cursor := some cursor
  address names expr := do
    let .var name := expr
      | throw "a path address must be the cursor or a name bound by 'if index'"
    if name == cursor then return ⟨1, fun ctx => ctx.base⟩
    let index ← binding names name "a successor"
    return ⟨1, fun ctx => (ctx.bindings index).val⟩
  probe expr := do
    let p ← compileProbe cursor f.array expr dir
    return ⟨p.cost, fun i _ => p.probe i⟩
  advance names name := do
    let index ← binding names name "a successor"
    return .advance fun ctx => ctx.bindings index

def compileWalk (dir : Indexed.Direction) (f : ArrayFn) (cursor : String) (body : DescentStmt) :
    Except String (Indexed.Walk dir f.params.length) := do
  checkCursor f cursor
  return (← compileVisit f (treeRules dir f cursor) body).close

private def wordRules (f : ArrayFn) (resume : N → Unit) (loop : Bool) :
    PathRules Indexed.bounded f.params.length (Expr × String) N where
  allowBreak := loop
  cursor := none
  address names expr := do
    let .var name := expr | throw "a checked address must be a name bound by 'if index'"
    let index ← binding names name "an index"
    return ⟨1, fun ctx => ctx.bindings index⟩
  probe pair := do
    checkArray f pair.2
    let offset ← formula (param f) pair.1
    return ⟨offset.cost, fun {n} _ vars => Indexed.probeWord n (offset.read vars)⟩
  advance _ target := return .advance fun _ => resume target

def compileGuard (f : ArrayFn) (cursor : String) (offset : Expr) (hit miss : CheckedBlock) :
    Except String (Indexed.Guard f.params.length) := do
  let body := PathStmt.probe cursor (offset, f.array) hit miss .done
  compilePath f (wordRules f Empty.elim false) [] (.ok Indexed.Guard.finish) body

def compileRepeat (f : ArrayFn) (limit : RepeatBound) (body : RepeatStmt) :
    Except String (Cost × Indexed.Path Indexed.bounded f.params.length 0) := do
  let visits ← match limit with
    | .fixed n => pure (Cost.lit n)
    | .length array => do checkArray f array; pure .param
    | .bits array => do checkArray f array; pure (.bits 0)
  return (visits, ← compileVisit f (wordRules f id true) body)

end V.Borrow
