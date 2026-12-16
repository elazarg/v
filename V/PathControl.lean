import V.PoolSyntax

namespace V.PathControl

abbrev Addresses (D : Type) := List (String × D)
def domains (names : Addresses D) := names.map Prod.snd

/-- A single traversal of the syntax handles names, shared continuations and
    lexical scope. The lowering decides what evidence accompanies a path. -/
structure Lowering {D : Type} (P N : Type) (Out : List D → Type u) where
  cursor : Option String := none
  finish : {m : List D} → Except String (Out m) :=
    .error "each visit must end in 'next' or 'break'"
  stop : {m : List D} → Out m
  advance : (names : Addresses D) → N → Except String (Out (domains names))
  step : (names : Addresses D) → IndexStmt →
    Except String (Out (domains names) → Except String (Out (domains names)))
  branch : {m : List D} → Expr → Except String (Out m → Out m → Out m)
  probe : {m : List D} → P →
    Except String ((d : D) × (Out (d :: m) → Out m → Out m))
  weaken : {m : List D} → {d : D} → Out m → Out (d :: m)
  /-- A counted loop introduces exactly one position. Its fallthrough
      resumes the loop. Only the enclosing continuation drops that position. -/
  counted : {m : List D} → String → Nat →
      Except String ((d : D) × Out (d :: m) × (Out (d :: m) → Out m → Out m)) :=
    fun _ _ => throw "a counted cursor requires an array visit"
  nest : {m : List D} → RepeatBound → Out m → Out m → Except String (Out m) :=
    fun _ _ _ => throw "nested repeat requires a bounded visit"

/-- Is the enclosing continuation reachable? Check this before lowering so
    two terminating arms cannot hide an invalid or unpriced suffix.
    Only the loop body gains an exit target. Its suffix keeps the
    enclosing target, which is absent in a standalone guard. -/
def fallsThrough (inLoop : Bool) : PathStmt P N → Except String Bool
  | .done => return true
  | .stop => if inLoop then .ok false else .error "'break' requires an enclosing traversal"
  | .next _ => if inLoop then .ok false else .error "'next' requires an enclosing traversal"
  | .step _ rest => fallsThrough inLoop rest
  | .nested _ body rest => do
    discard <| fallsThrough true body
    fallsThrough inLoop rest
  | .branch _ yes no rest | .probe _ _ yes no rest => do
    let left ← fallsThrough inLoop yes
    let right ← fallsThrough inLoop no
    if left || right then fallsThrough inLoop rest
    else
      let .done := rest | throw "unreachable statement after both arms leave the visit"
      return false

private def fresh (check : String → Except String Unit) (cursor : Option String)
    (names : Addresses D) (name : String) : Except String Unit := do
  check name
  if cursor == some name || names.any (·.1 == name) then
    throw s!"index '{name}' shadows an existing index"

/-- Compile the shared tail once in the original scope. Only fallthrough
    uses it. A terminating arm supplies its own path and price instead.
    The missing-decision error is relevant only if a path reaches it. -/
def compilePath {D : Type} {Out : List D → Type u} (check : String → Except String Unit)
    (rules : Lowering P N Out) (names : Addresses D)
    (tail : Except String (Out (domains names))) :
    PathStmt P N → Except String (Out (domains names))
  | .done => tail
  | .stop => .ok rules.stop
  | .next target => rules.advance names target
  | .nested limit body rest => do
    if let .counted name array divisor := limit then
      let ⟨d, finish, loop⟩ ← rules.counted (m := domains names) array divisor
      return ← (fresh check rules.cursor names name).bind fun _ => do
        let inner ← compilePath check rules ((name, d) :: names) (.ok finish) body
        return loop inner (← compilePath check rules names tail rest)
    let inner ← compilePath check rules names rules.finish body
    rules.nest limit inner (← compilePath check rules names tail rest)
  | .step op rest => do
    let prepend ← rules.step names op
    prepend (← compilePath check rules names tail rest)
  | .branch test yes no rest => do
    let branch ← rules.branch test
    let join := compilePath check rules names tail rest
    return branch (← compilePath check rules names join yes)
      (← compilePath check rules names join no)
  | .probe name index yes no rest => do
    (fresh check rules.cursor names name).bind fun _ => do
      let ⟨d, probe⟩ ← rules.probe index
      let join := compilePath check rules names tail rest
      return probe (← compilePath check rules ((name, d) :: names) (join.map (rules.weaken (d := d))) yes)
        (← compilePath check rules names join no)

def compileVisit {D : Type} {Out : List D → Type u} (check : String → Except String Unit)
    (rules : Lowering P N Out) (body : PathStmt P N) : Except String (Out []) :=
  (fallsThrough true body).bind fun _ => compilePath check rules [] rules.finish body

end V.PathControl
