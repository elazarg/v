import V.Linear

namespace V.Linear

/-- Keep the source declaration beside its resolved port. A user-defined
    name can refer only to earlier entries or to a primitive. -/
structure TypeEnv where
  private entries : Std.HashMap String (LinearType × Port) := {}

namespace TypeEnv

private def find? (ts : TypeEnv) (name : String) : Option Port :=
  match ts.entries[name]? with
  | some (_, port) => some port
  | none => primitives.find? (·.name == name)

private def lookup (ts : TypeEnv) (name : String) : Except String Port :=
  match ts.find? name with
  | some p => .ok p
  | none => .error s!"unknown linear type '{name}'"

def resolveShape (ts : TypeEnv) : OwnShape → Except String Port
  | .name name => ts.lookup name
  | .pair left right => return .pair (← ts.resolveShape left) (← ts.resolveShape right)

/-- Use the same public exit rule as summary printing. -/
def publicExits (ts : TypeEnv) (p : Port) : Bool :=
  p.publicExits (ts.entries[p.name]?.map Prod.fst).toList

private def inaccessible (name : String) : Except String α :=
  .error s!"constructors of '{name}' are private to its defining module"

def checkMatch (ts : TypeEnv) (origin name : String) : Except String Unit := do
  if let some (d, _) := ts.entries[name]? then
    unless d.origin == origin || d.publicCases do inaccessible name

/-- These hints only explain a rejection. Authority to construct a value
    comes from a declaration in the current module, including for exits. -/
private def primitiveHint (p : Port) : String := Id.run do
  if p == reservation then return "use reserve to construct a reservation"
  if p == opening then return "use start to construct an opening"
  if p == progress then return "use advance to construct progress"
  if p == loanResult || p == arrayLoanResult then return "use borrow to construct a loan"
  if p == commitResult then return "use borrow to construct a commit"
  if p == patchResult then return "use commit(...) or trim to construct a patch"
  return s!"cannot wrap primitive '{p.name}'"

def wrapTarget (ts : TypeEnv) (origin name : String) : Except String Port := do
  if let some (d, port) := ts.entries[name]? then
    if d.origin == origin then return port
    return ← inaccessible name
  throw (primitiveHint (← ts.lookup name))

private def component (root : Port) (path : List Bool) (what : String) : Except String Port := do
  let mut owner := root
  for right in path do
    let .pair a b := owner | throw s!"{what} path requires a pair of owners"
    owner := if right then b else a
  return owner

/-- A definition projects an existing resource from a private payload.
    Validate every declaration even when no function mentions its name. -/
private def checkMeasures (d : LinearType) (root : Port) : Except String Unit := do
  if d.measures.isEmpty then return
  unless (d.measures.map MeasureDecl.name).Nodup do
    throw s!"duplicate measure in '{d.name}'"
  unless (d.measures.map MeasureDecl.path).Nodup do
    throw s!"duplicate measure projection in '{d.name}'"
  let .choice _ _ payload .void := root
    | throw "measures require a single private constructor"
  if d.publicCases then throw "measures require a single private constructor"
  for m in d.measures do
    if m.name == "spare" then throw "'spare' is reserved for arrays"
    let leaf ← component payload m.path "measure"
    match m.source with
    | "spare" => unless leaf = .array do throw "spare measure requires an array"
    | "reserved" => unless leaf = .pending do throw "reserved measure requires a pending reservation"
    | _ => throw s!"unknown measure source '{m.source}'"

/-- Resolve only against the selected nominal type. No constructor or
    payload path is available in a client clause. -/
def projection (ts : TypeEnv) (root : Port) (fields : List Bool) (name : String) :
    Except String MeasurePath := do
  let owner ← component root fields (if name == "spare" then "spare" else "measure")
  let path := fields.map MeasureStep.field
  if name == "spare" then
    unless owner = .array do throw "spare requires an array at the selected component"
    return path
  let some (d, _) := ts.entries[owner.name]?
    | throw s!"'{owner.name}' has no measure '{name}'"
  let some m := d.measures.find? (·.name == name)
    | throw s!"'{owner.name}' has no measure '{name}'"
  return path ++ [.unwrap] ++ m.path.map MeasureStep.field

def build (decls : List LinearType) : Except String TypeEnv := do
  let mut ts : TypeEnv := {}
  for d in decls do
    if (ts.find? d.name).isSome then throw s!"duplicate linear type '{d.name}'"
    if d.cases.isEmpty then throw s!"linear type '{d.name}' has no constructors"
    unless (d.cases.map Prod.fst).Nodup do throw s!"duplicate constructor in '{d.name}'"
    let mut row := Port.void
    for (tag, name) in d.cases.reverse do
      row := .choice d.name tag (← ts.resolveShape name) row
    checkMeasures d row
    ts := ⟨ts.entries.insert d.name (d, row)⟩
  return ts

end TypeEnv
end V.Linear
