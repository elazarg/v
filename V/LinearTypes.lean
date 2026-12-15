import V.Linear

namespace V.Linear

/-- Each public name has a path from this owner to the underlying stock.
    A forwarding declaration shares the already resolved suffix. -/
private structure TypeEntry where
  decl : LinearType
  port : Port
  measures : List (String × MeasurePath)

/-- A user-defined name can refer only to earlier entries or to a primitive. -/
structure TypeEnv where
  private entries : Std.HashMap String TypeEntry := {}

namespace TypeEnv

-- Primitive-only libraries have no nominal types. Avoid calling the opaque
-- String.hash on this path so the kernel can reduce the source linker.
private def entry? (ts : TypeEnv) (name : String) : Option TypeEntry :=
  if ts.entries.isEmpty then none else ts.entries[name]?

private theorem entry?_eq (ts : TypeEnv) (name : String) :
    ts.entry? name = ts.entries[name]? := by
  unfold entry?
  split
  · rename_i empty
    exact (Std.HashMap.getElem?_eq_none
      (Std.HashMap.isEmpty_iff_forall_not_mem.mp empty name)).symm
  · rfl

private def find? (ts : TypeEnv) (name : String) : Option Port :=
  match ts.entry? name with
  | some e => some e.port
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
  p.publicExits ((ts.entry? p.name).map (·.decl)).toList

private def inaccessible (name : String) : Except String α :=
  .error s!"constructors of '{name}' are private to its defining module"

def checkMatch (ts : TypeEnv) (origin name : String) : Except String Unit := do
  if let some e := ts.entries[name]? then
    unless e.decl.origin == origin || e.decl.publicCases do inaccessible name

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
  if let some e := ts.entries[name]? then
    if e.decl.origin == origin then return e.port
    return ← inaccessible name
  throw (primitiveHint (← ts.lookup name))

private def component (root : Port) (path : List Bool) (what : String) : Except String Port := do
  let mut owner := root
  for right in path do
    let .pair a b := owner | throw s!"{what} path requires a pair of owners"
    owner := if right then b else a
  return owner

/-- Only the selected nominal owner's declared measures can be forwarded.
    In particular, a field path cannot step through a private constructor. -/
private def namedMeasure? (ts : TypeEnv) (owner : Port) (name : String) : Option MeasurePath := do
  let .choice typeName .. := owner | none
  let e ← ts.entries[typeName]?
  e.measures.lookup name

private def measureSource (ts : TypeEnv) (owner : Port) (name : String) :
    Except String MeasurePath := do
  if let some path := ts.namedMeasure? owner name then return path
  match name, owner with
  | "spare", .array | "reserved", .pending => return []
  | "spare", _ => throw "spare measure requires an array"
  | "reserved", _ => throw "reserved measure requires a pending reservation"
  | _, _ => throw s!"unknown measure source '{name}': '{owner.name}' has no measure '{name}'"

/-- Check every declaration, even when no function mentions its name.
    Distinct measures of one component can reach different leaves. -/
private def checkMeasures (ts : TypeEnv) (d : LinearType) (root : Port) :
    Except String (List (String × MeasurePath)) := do
  if d.measures.isEmpty then return []
  unless (d.measures.map MeasureDecl.name).Nodup do
    throw s!"duplicate measure in '{d.name}'"
  let .choice _ _ payload .void := root
    | throw "measures require a single private constructor"
  if d.publicCases then throw "measures require a single private constructor"
  let measures ← d.measures.mapM fun m => do
    if m.name == "spare" then throw "'spare' is reserved for arrays"
    let leaf ← component payload m.path "measure"
    let tail ← ts.measureSource leaf m.source
    return (m.name, MeasureStep.unwrap :: (m.path.map MeasureStep.field ++ tail))
  unless (measures.map Prod.snd).Nodup do
    throw s!"duplicate measure projection in '{d.name}'"
  return measures

/-- Resolve only against the selected nominal type. No constructor or
    payload path is available in a client clause. -/
def projection (ts : TypeEnv) (root : Port) (fields : List Bool) (name : String) :
    Except String MeasurePath := do
  let owner ← component root fields (if name == "spare" then "spare" else "measure")
  let path := fields.map MeasureStep.field
  if name == "spare" then
    unless owner = .array do throw "spare requires an array at the selected component"
    return path
  let some tail := ts.namedMeasure? owner name
    | throw s!"'{owner.name}' has no measure '{name}'"
  return path ++ tail

def build (decls : List LinearType) : Except String TypeEnv := do
  let mut ts : TypeEnv := {}
  for d in decls do
    if (ts.find? d.name).isSome then throw s!"duplicate linear type '{d.name}'"
    if d.cases.isEmpty then throw s!"linear type '{d.name}' has no constructors"
    unless (d.cases.map Prod.fst).Nodup do throw s!"duplicate constructor in '{d.name}'"
    let mut row := Port.void
    for (tag, name) in d.cases.reverse do
      row := .choice d.name tag (← ts.resolveShape name) row
    let measures ← ts.checkMeasures d row
    ts := ⟨ts.entries.insert d.name ⟨d, row, measures⟩⟩
  return ts

end TypeEnv
end V.Linear
