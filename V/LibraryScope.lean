import V.LibraryNames
import V.Parser
import V.Linear

namespace V.Library

/-- The ordinal identifies the defining file, even through re-exports.
    Keep immediate signature dependencies for checking each export list. -/
structure Binding where
  ordinal : Nat
  types : List String := []
  readers : Nat := 0

abbrev Bindings := Std.HashMap String Binding

structure Scope where
  types : Bindings := {}
  owners : Bindings := {}
  arrays : Bindings := {}
  words : WordEnv := {}

private def primitive (name : String) := Linear.primitives.any (·.name == name)

private def combine (kind : String) (left right : Bindings) : Except String Bindings := do
  let mut result := left
  for (name, entry) in right do
    if let some existing := left[name]? then
      unless existing.ordinal == entry.ordinal do throw s!"duplicate {kind} '{name}'"
    result := result.insert name entry
  return result

/-- Diamond imports share a declaration. A second definition of the
    same visible name is ambiguous, even if a later export would hide it. -/
def Scope.merge (left right : Scope) : Except String Scope := do
  let types ← combine "linear type" left.types right.types
  let owners ← combine "ownership function" left.owners right.owners
  let arrays ← combine "array function" left.arrays right.arrays
  for (name, _) in owners do
    if arrays.contains name then throw s!"duplicate function '{name}'"
  let mut words := left.words
  for (name, entry) in right.words do
    if let some existing := words[name]? then
      unless existing.1 == entry.1 do throw s!"duplicate word function '{name}'"
    words := words.insert name entry
  for (name, _) in words do
    if arrays.contains name || owners.contains name then throw s!"duplicate function '{name}'"
  return { types, owners, arrays, words }

private def declarations (ordinal : Nat) (src : Parser.Preamble) : Except String Scope := do
  let mut types : Bindings := {}
  let mut owners : Bindings := {}
  let mut arrays : Bindings := {}
  for t in src.types do
    if primitive t.name || types.contains t.name then throw s!"duplicate linear type '{t.name}'"
    -- A client can pattern match only public exits. Check private payloads
    -- in the defining scope below and keep their names local when hidden.
    let deps := if t.publicCases then t.cases.flatMap (·.2.names) else []
    types := types.insert t.name { ordinal, types := deps }
  for f in src.owners do
    if owners.contains f.name then throw s!"duplicate ownership function '{f.name}'"
    owners := owners.insert f.name { ordinal, types := f.input.names ++ f.output.names }
  for f in src.functions do
    if arrays.contains f.name then throw s!"duplicate array function '{f.name}'"
    arrays := arrays.insert f.name { ordinal, readers := f.inputs.length }
  return { types, owners, arrays }

private def checkType (scope : Scope) (shape : OwnShape) : Except String Unit := do
  for name in shape.names do
    unless primitive name || scope.types.contains name do
      throw s!"linear type '{name}' is not visible in this library"

private def checkReference (scope : Scope) : OwnReference → Except String Unit
  | .owner _ fn => do
    unless scope.owners.contains fn do
      throw s!"ownership function '{fn}' is not visible in this library"
  | .array fn => do
    unless scope.arrays.contains fn do
      throw s!"array function '{fn}' is not visible in this library"
  | .typeName typeName => checkType scope typeName

/-- Validate in the importing file's own scope, before flattening. A
    definition visible only to a sibling must never satisfy a reference. -/
def Scope.extend (imports : Scope) (ordinal : Nat) (src : Parser.Preamble) :
    Except String Scope := do
  let words ← imports.words.extend ordinal src.words
    (independentErrors src.types src.functions src.owners)
  let scope ← { imports with words }.merge (← declarations ordinal src)
  for t in src.types do
    for (_, payload) in t.cases do
      (checkType scope payload).mapError fun msg => s!"in {t.name}: {msg}"
  for f in src.owners do
    let context := fun msg => atLine f.source.line "own fn" s!"in {f.name}: {msg}"
    (checkType scope f.input).mapError context
    (checkType scope f.output).mapError context
    for ref in f.body.flatMap OwnStmt.references do
      (checkReference scope ref).mapError context
  for f in src.functions do
    for callee in f.calls do
      (checkReference scope (.array callee)).mapError fun msg =>
        atLine f.source.line "fn" s!"in {f.name}: {f.source.atCall callee msg}"
  return scope

private def select (scope : Scope) (names : List String) : Except String Scope := do
  let mut seen : Std.HashSet String := {}
  for name in names do
    if seen.contains name then throw s!"duplicate export '{name}'"
    let function := scope.owners.contains name || scope.arrays.contains name || scope.words.contains name
    if function && scope.types.contains name then throw s!"ambiguous export '{name}'"
    unless function || scope.types.contains name do throw s!"unknown export '{name}'"
    seen := seen.insert name
  let keep := fun (bindings : Bindings) => bindings.filter fun name _ => seen.contains name
  let surface : Scope := ⟨keep scope.types, keep scope.owners, keep scope.arrays,
    scope.words.filter fun name _ => seen.contains name⟩
  -- Checking each immediate edge also covers nested product payloads,
  -- transitive dependencies and declarations re-exported from another file.
  for bindings in [surface.types, surface.owners] do
    for (name, binding) in bindings do
      for dep in binding.types do
        unless primitive dep || surface.types.contains dep do
          throw s!"export '{name}' refers to private type '{dep}'"
  return surface

def Scope.surface (scope : Scope) (exports : Option (Nat × List String)) : Except String Scope :=
  match exports with
  | none => .ok scope
  | some (line, names) => (select scope names).mapError fun msg => s!"line {line}: {msg}"

private def resolve (localNames publicNames : Bindings) (name : String) : String :=
  match localNames[name]? with
  | none => name -- primitive
  | some binding =>
    if publicNames[name]?.any (·.ordinal == binding.ordinal) then name
    else ModuleName.qualify binding.ordinal name

/-- A name is public if this exact definition reaches the root by any
    route. Rewriting an entire file with its own map prevents capture. -/
def Scope.names (scope root : Scope) : Names where
  typeName := resolve scope.types root.types
  owner := resolve scope.owners root.owners
  array := resolve scope.arrays root.arrays

end V.Library
