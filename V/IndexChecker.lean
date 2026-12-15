import V.VisitEvidence
import V.IndexCall

namespace V.Borrow

private def checkCursor (f : ArrayFn) (cursor : String) : Except String Unit := do
  checkBinder f "index cursor" cursor

/-- All indexed blocks use identical word operations. Only the evidence
    required to bind an address depends on the kind of traversal. -/
private def instruction {scope : Nat → Type} (f : ArrayFn)
    (resolve : IndexExpr → Except String (Indexed.Location scope))
    (op : IndexStmt) : Except String (Indexed.Instruction f.params.length scope) := do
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
  | .call .. => throw "fixed calls require a checked 'if index' block or a bounded 'repeat' visit"
  | .load array idx dest =>
    let loc ← address "load" array idx
    let target ← wordIndex f dest
    return ⟨.load loc target, some target, fun i h _ _ s => Indexed.untouched target i s.vars _ h⟩
  | .store array idx value =>
    let v ← timedFormula (param f) value
    return ⟨.store (← address "store" array idx) v, none, fun _ _ _ _ _ => rfl⟩
  | .swap left i right j =>
    return ⟨.swap (← address "swap-left" left i) (← address "swap-right" right j), none,
      fun _ _ _ _ _ => rfl⟩
  | .set name value =>
    let v ← timedFormula (param f) value
    let target ← wordIndex f name
    return ⟨.assign target v, some target, fun i h _ _ s => Indexed.untouched target i s.vars _ h⟩

private def compileBlock {scope : Nat → Type} (f : ArrayFn)
    (resolve : IndexExpr → Except String (Indexed.Location scope)) (body : List IndexStmt) :
    Except String (Indexed.Action f.params.length scope) := do
  let mut block := Indexed.Action.skip
  for stmt in body do
    block := block.seq (← instruction f resolve stmt).action
  return block

def compileIndexed (f : ArrayFn) (cursor : String) (d : Nat) (pos : 0 < d)
    (body : List IndexStmt) : Except String (Indexed.Block f.params.length d) := do
  checkCursor f cursor
  compileBlock f (Indexed.compileAddress cursor f.array d pos) body

private abbrev Addresses := List (String × Indexed.Domain)

private def domains (names : Addresses) := names.map Prod.snd

/-- The compiler for a path is independent of the traversal driver.
    A driver supplies the available addresses, probes and resume evidence. -/
private structure PathRules (r : Indexed.Rule) (k : Nat) (P N α : Type) [Indexed.Price α] where
  cursor : Option String
  allowBreak : Bool := true
  instruction : (names : Addresses) → IndexStmt →
    Except String (Indexed.Path r k (domains names) α → Indexed.Path r k (domains names) α)
  probe : P → Except String ((d : Indexed.Domain) × Indexed.Probe r k d)
  advance : (names : Addresses) → N → Except String (Indexed.Path r k (domains names) α)
  nest : {m : List Indexed.Domain} → RepeatBound → Indexed.Path r k m α → Indexed.Path r k m α →
      Except String (Indexed.Path r k m α) :=
    fun _ _ _ => throw "nested repeat requires a bounded visit"

/-- A single traversal of the syntax handles names, shared continuations and
    lexical scope. The lowering decides what evidence accompanies a path. -/
private structure Lowering (P N : Type) (Out : List Indexed.Domain → Type) where
  cursor : Option String := none
  allowBreak : Bool := true
  stop : {m : List Indexed.Domain} → Out m
  advance : (names : Addresses) → N → Except String (Out (domains names))
  step : (names : Addresses) → IndexStmt →
    Except String (Out (domains names) → Except String (Out (domains names)))
  branch : {m : List Indexed.Domain} → Expr → Except String (Out m → Out m → Out m)
  probe : {m : List Indexed.Domain} → P →
    Except String ((d : Indexed.Domain) × (Out (d :: m) → Out m → Out m))
  weaken : {m : List Indexed.Domain} → {d : Indexed.Domain} → Out m → Out (d :: m)
  nest : {m : List Indexed.Domain} → RepeatBound → Out m → Out m → Except String (Out m) :=
    fun _ _ _ => throw "nested repeat requires a bounded visit"

private def PathRules.lower {α : Type} [Indexed.Price α] (f : ArrayFn)
    (rules : PathRules r f.params.length P N α) :
    Lowering P N (fun m => Indexed.Path r f.params.length m α) where
  cursor := rules.cursor
  allowBreak := rules.allowBreak
  stop := .stop
  advance := rules.advance
  step names stmt := do
    let prepend ← rules.instruction names stmt
    return fun rest => .ok (prepend rest)
  branch test := do
    return .branch (← timedFormula (param f) test)
  probe index := do
    let ⟨d, candidate⟩ ← rules.probe index
    return ⟨d, .probe candidate⟩
  weaken := Indexed.Path.weaken
  nest := rules.nest

/-- Is the enclosing continuation reachable? Check this before lowering so
    two terminating arms cannot hide an invalid or unpriced suffix. -/
private def fallsThrough : PathStmt P N → Except String Bool
  | .done => return true
  | .stop | .next _ => return false
  | .step _ rest => fallsThrough rest
  | .nested _ body rest => do
    discard <| fallsThrough body
    fallsThrough rest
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
private def compilePath {Out : List Indexed.Domain → Type} (f : ArrayFn) (rules : Lowering P N Out) (names : Addresses)
    (tail : Except String (Out (domains names))) :
    PathStmt P N → Except String (Out (domains names))
  | .done => tail
  | .stop => if rules.allowBreak then .ok rules.stop else .error "'break' requires an enclosing traversal"
  | .next target => rules.advance names target
  | .nested limit body rest => do
    let inner ← compilePath f rules names (.error "each visit must end in 'next' or 'break'") body
    rules.nest limit inner (← compilePath f rules names tail rest)
  | .step op rest => do
    let prepend ← rules.step names op
    prepend (← compilePath f rules names tail rest)
  | .branch test yes no rest => do
    let branch ← rules.branch test
    let join := compilePath f rules names tail rest
    return branch (← compilePath f rules names join yes)
      (← compilePath f rules names join no)
  | .probe name index yes no rest => do
    checkCursor f name
    if rules.cursor == some name || names.any (·.1 == name) then
      throw s!"index '{name}' shadows an existing index"
    let ⟨d, probe⟩ ← rules.probe index
    let join := compilePath f rules names tail rest
    return probe (← compilePath f rules ((name, d) :: names) (join.map (rules.weaken (d := d))) yes)
      (← compilePath f rules names join no)

private def compileVisit {Out : List Indexed.Domain → Type} (f : ArrayFn) (rules : Lowering P N Out)
    (body : PathStmt P N) : Except String (Out []) := do
  discard <| fallsThrough body
  compilePath f rules [] (.error "each visit must end in 'next' or 'break'") body

private def binding (names : Addresses) (name kind : String) : Except String (Fin (domains names).length) :=
  let index := names.findIdx (·.1 == name)
  if h : index < (domains names).length then .ok ⟨index, h⟩
  else .error s!"'{name}' is not {kind} checked on this path"

private def compileProbe (cursor array : String) (expr : IndexExpr) :
    (dir : Indexed.Direction) → Except String (Indexed.Candidate dir)
  | .down => Indexed.compileCandidate cursor array expr
  | .up => Indexed.compileParent cursor expr

private def treeRules (dir : Indexed.Direction) (f : ArrayFn) (cursor : String) :
    PathRules (Indexed.tree dir) f.params.length IndexExpr String Nat where
  cursor := some cursor
  instruction names stmt := do
    let resolve : IndexExpr → Except String (Indexed.Location (Indexed.Scope (Indexed.tree dir) (domains names))) := fun expr => do
      let .var name := expr
        | throw "a path address must be the cursor or a name bound by 'if index'"
      if name == cursor then return ⟨1, fun ctx => ctx.base⟩
      let index ← binding names name "a successor"
      return ⟨1, fun ctx => (ctx.bindings index).val⟩
    return .step (← instruction f resolve stmt).action
  probe expr := do
    let p ← compileProbe cursor f.array expr dir
    return ⟨.destination, p.cost, fun i _ => .full (p.probe i) p.cost⟩
  advance names name := do
    let index ← binding names name "a successor"
    return .advance fun ctx => ctx.bindings index

def compileWalk (dir : Indexed.Direction) (f : ArrayFn) (cursor : String) (body : DescentStmt) :
    Except String (Indexed.Walk dir f.params.length) := do
  checkCursor f cursor
  return (← compileVisit f ((treeRules dir f cursor).lower f) body).close

private def domain (f : ArrayFn) (array : String) : Except String Indexed.Domain := do
  if array == f.array then return .destination
  let i := f.inputs.idxOf array
  if i < f.inputs.length then return .reader i
  if f.inputs.isEmpty then throw s!"'{array}' is not the borrowed array '{f.array}'"
  throw s!"unknown array '{array}', expected '{f.array}' or a declared reader"

/-- The check is static, even when the reader and destination happen to
    have the same initialized length at the call site. -/
private def checkedPosition (names : Addresses) (array : String) (d : Indexed.Domain)
    (expr : IndexExpr) : Except String
      ({n : Nat} → (ctx : Indexed.Scope Indexed.bounded (domains names) n) →
        Fin (d.length n ctx.base)) := do
  let .var name := expr | throw "a checked address must be a name bound by 'if index'"
  let index ← binding names name "an index"
  if same : (domains names)[index] = d then
    return fun {n} ctx => (ctx.bindings index).cast (congrArg (Indexed.Domain.length n ctx.base) same)
  throw s!"index '{name}' was checked for a different array, expected '{array}'"

private def checkedAction (f : ArrayFn) (names : Addresses) (op : IndexStmt) :
    Except String (Indexed.Instruction f.params.length (Indexed.Scope Indexed.bounded (domains names))) := do
  let writable (array : String) : Except String Unit := do
    if f.inputs.contains array then throw s!"cannot write read-only input '{array}'"
  match op with
  | .load array expr dest =>
    if let .reader i ← domain f array then
      let read ← checkedPosition names array (.reader i) expr
      let target ← wordIndex f dest
      return ⟨⟨2, fun ctx s =>
        let pos := read ctx
        let v := (Indexed.readerAt ctx.base i).data[pos.val]'pos.isLt
        let v := if f.traceIndex then dbgTrace s!"load {array} {pos.val}" (fun _ => v) else v
        Timed.full ({ s with vars := s.vars.set target.val v target.isLt } : Indexed.State _ _) 2⟩, some target,
        fun i h _ _ s => Indexed.untouched target i s.vars _ h⟩
  | .store array .. => writable array
  | .swap left _ right _ => writable left; writable right
  | .set .. | .call .. => pure ()
  instruction f (fun expr => do
    let read ← checkedPosition names f.array .destination expr
    return ⟨1, fun ctx => read ctx⟩) op

private def wordProbe (f : ArrayFn) (d : Indexed.Domain) (expr : Expr) :
    Except String (Indexed.Probe Indexed.bounded f.params.length d) := do
  let offset ← timedFormula (param f) expr
  return ⟨expr.cost, fun {n} inputs vars =>
    (offset vars).map (Indexed.probeWord (d.length n inputs))⟩

private def wordRules (fs : Table) (f : ArrayFn) (resume : N → Unit) (loop : Bool) :
    PathRules Indexed.bounded f.params.length (Expr × String) N Cost where
  allowBreak := loop
  cursor := none
  instruction names stmt := do
    if let .call name array args dest := stmt then
      return .call (← compileFixedCall fs f name array args dest)
    return .step (← checkedAction f names stmt).action
  probe pair := do
    let d ← domain f pair.2
    return ⟨d, ← wordProbe f d pair.1⟩
  advance _ target := return .advance fun _ => resume target

def compileGuard (fs : Table) (f : ArrayFn) (cursor : String) (offset : Expr) (hit miss : CheckedBlock)
    (array : String) :
    Except String (Indexed.Scan f.params.length) := do
  let body := PathStmt.probe cursor (offset, array) hit miss .done
  let rules := (wordRules fs f Empty.elim false).lower f
  return .once (← compilePath f rules [] (.ok Indexed.Guard.finish) body)

private def visitLimit (f : ArrayFn) : RepeatBound → Except String Indexed.Limit
  | .amortized .. => throw "an amortized repeat must be a top-level visit loop"
  | .fixed n => return ⟨.destination, .lit n⟩
  | .length array => return ⟨← domain f array, .param⟩
  | .bits array => return ⟨← domain f array, .bits 0⟩

private def readFormula (f : ArrayFn) (e : Expr) :
    Except String {v // formula (param f) e = .ok v} :=
  match formula (param f) e with
  | .ok v => .ok ⟨v, rfl⟩
  | .error msg => .error msg

open Indexed in
private def checkTarget {k stride : Nat} {cursor : Fin k} {m : List Domain}
    (rest : Progress cursor stride m) (target : Option (Fin k)) (failure : String) :
    Except String (PLift (target ≠ some cursor ∨ (rest.idle = 0 ∧ rest.advances = false))) := do
  if safe : target ≠ some cursor ∨ (rest.idle = 0 ∧ rest.advances = false) then
    return ⟨safe⟩
  throw failure

open Indexed in
private def progressRules (fs : Table) (f : ArrayFn) (cursor : Fin f.params.length) (stride : Nat) :
    Lowering (Expr × String) Unit (Progress cursor stride) where
  stop := .stop
  advance _ _ := return .advance
  weaken := Progress.weaken
  step names stmt := do
    if let .call name array args dest := stmt then
      let call ← compileFixedCall fs f name array args dest
      -- Zero supplies a candidate. Coefficient comparison must certify
      -- that it covers every length before it can pay for a visit.
      let cap := call.bound.eval 0
      if paid : call.bound.le (.lit cap) = true then
        return fun rest => do
          let ⟨safe⟩ ← checkTarget rest call.dest.target
            "amortize cannot track a cursor overwritten by a call before 'next'"
          return .call call cap (Cost.le_sound paid) rest safe
      throw s!"amortize requires a constant step bound for '{name}', use ordinary 'repeat' for a length-dependent call"
    if let .set name e := stmt then
      if !e.variableCost && (← wordIndex f name) = cursor then
        let ⟨value, ok⟩ ← readFormula f e
        return Progress.update f cursor stride e value ok
    let op ← checkedAction f names stmt
    return fun rest => do
      let ⟨safe⟩ ← checkTarget rest op.target (
        if let .set .. := stmt then
          s!"amortize needs a single cursor increment by {stride} on a continuing path"
        else "amortize cannot track a cursor overwritten by a load before 'next'")
      return .step op.action rest (safe.imp_left fun h => op.preserves cursor h)
  branch test := do
    if test.variableCost then
      let v ← timedFormula (param f) test
      return fun yes no => .branch v yes no
    let ⟨value, ok⟩ ← readFormula f test
    return Progress.test f cursor stride test value ok
  probe pair := do
    let d ← domain f pair.2
    if pair.1.variableCost then
      let p ← wordProbe f d pair.1
      return ⟨d, fun yes no => .probe p yes no⟩
    let ⟨offset, ok⟩ ← readFormula f pair.1
    return ⟨d, Progress.checked f cursor stride d pair.1 offset ok⟩
  nest _ _ _ := throw "amortize requires a visit without nested repeats"

/-- Expose the checked visit before closing its range and progress obligations.
    This lets a refinement proof compare each pair of decisions before
    lifting the result through the traversal. -/
def compileProgress (fs : Table) (f : ArrayFn) (cursor : Fin f.params.length) (stride : Nat)
    (body : RepeatStmt) : Except String (Indexed.Progress cursor stride []) :=
  compileVisit f (progressRules fs f cursor stride) body

private def compileAmortized (fs : Table) (f : ArrayFn) (limit : RepeatBound) (name : String) (stride : Nat)
    (body : RepeatStmt) : Except String (Indexed.Scan f.params.length) := do
  let visits ← visitLimit f limit
  let cursor ← wordIndex f name
  if pos : stride > 0 ∧ stride < radix then
    let p ← compileProgress fs f cursor stride body
    unless p.advances do throw s!"amortize '{name}' found no advancing path to 'next'"
    if range : p.needsRange = false then
      if room : p.needsRoom = false then
        return p.finish visits pos.1 range room
      throw s!"amortize '{name}' needs a successful index check at offset {stride - 1} from the cursor before advancing"
    let guard := s!"if {name} > {radix - stride - 1}" ++ " { break; }"
    throw s!"amortize '{name}' cannot exclude word wraparound, guard with '{guard}' before advancing"
  throw "amortize requires a positive stride that fits a word"

def compileRepeat (fs : Table) (f : ArrayFn) (limit : RepeatBound) (body : RepeatStmt) :
    Except String (Indexed.Scan f.params.length) := do
  if let .amortized bound name stride := limit then
    return ← compileAmortized fs f bound name stride body
  let rules := { wordRules fs f (id (α := Unit)) true with
    nest := fun bound inner rest => do return .nested (← visitLimit f bound) inner rest }
  return .uniform (← visitLimit f limit) (← compileVisit f (rules.lower f) body)

end V.Borrow
