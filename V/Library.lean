import V.Parser
import V.Linear

namespace V.Library

open System

private structure Visible where
  types : Std.HashSet String
  owners : Std.HashSet String
  arrays : Std.HashSet String

private def Visible.includeImports (localNames imported : Visible) : Visible where
  types := localNames.types ∪ imported.types
  owners := localNames.owners ∪ imported.owners
  arrays := localNames.arrays ∪ imported.arrays

private structure Loaded where
  /-- Names visible to each completed library through its own imports. -/
  visible : Std.HashMap FilePath Visible := {}
  /-- Reverse of the dependency-first declaration order. -/
  functions : List (FilePath × ArrayFn) := []
  types : List LinearType := []
  owners : List (FilePath × OwnFn) := []

private def readParsed (path : FilePath) (parseSource : String → Except String α) : IO α := do
  let source ← try IO.FS.readFile path
    catch err => throw (IO.userError s!"{path}: {err}")
  match parseSource source with
  | .ok parsed => return parsed
  | .error msg => throw (IO.userError s!"{path}: {msg}")

private def importPath (importer : FilePath) (name : String) : IO FilePath := do
  let relative : FilePath := ⟨name⟩
  unless relative.isRelative && relative.extension == some "vlib" do
    throw (IO.userError s!"{importer}: expected a relative .vlib import, found '{name}'")
  let path := (importer.parent.getD ".") / relative
  try IO.FS.realPath path
  catch err => throw (IO.userError s!"{importer}: cannot resolve import '{name}' ({path}): {err}")

private def checkType (source : SourceLocation) (decl : String) (visible : Visible)
    (shape : OwnShape) : IO Unit := do
  for name in shape.names do
    unless Linear.primitives.any (·.name == name) || visible.types.contains name do
      let msg := s!"in {decl}: linear type '{name}' is not visible in this library"
      throw (IO.userError (source.addContext msg))

private def checkReference (source : SourceLocation) (owner : String) (visible : Visible) :
    OwnReference → IO Unit
  | .owner _ fn => do
    unless visible.owners.contains fn do
      let msg := s!"in {owner}: ownership function '{fn}' is not visible in this library"
      throw (IO.userError (source.addContext msg))
  | .array fn => do
    unless visible.arrays.contains fn do
      let msg := s!"in {owner}: array function '{fn}' is not visible in this library"
      throw (IO.userError (source.addContext msg))
  | .typeName typeName => checkType source owner visible typeName

private partial def loadLibrary (path : FilePath) (active : List FilePath)
    (loaded : Loaded) : IO (Loaded × Visible) := do
  if active.contains path then
    let cycle := String.intercalate " -> " ((path :: active).reverse.map FilePath.toString)
    throw (IO.userError s!"library import cycle: {cycle}")
  if let some visible := loaded.visible[path]? then
    return (loaded, visible)
  let (imports, types, owners, functions) ← readParsed path parseModule
  let owners := owners.map fun fn =>
    { fn with origin := path.toString, source.path := path.toString }
  let functions := functions.map fun fn => { fn with source.path := path.toString }
  let mut loaded := loaded
  let mut visible : Visible := {
    types := Std.HashSet.ofList (types.map (·.name))
    owners := Std.HashSet.ofList (owners.map (·.name))
    arrays := Std.HashSet.ofList (functions.map (·.name))
  }
  for dependency in imports do
    let (next, names) ← loadLibrary (← importPath path dependency) (path :: active) loaded
    loaded := next
    visible := visible.includeImports names
  for type in types do
    for (_, payload) in type.cases do
      checkType { path := path.toString } type.name visible payload
  for fn in owners do
    checkType fn.source fn.name visible fn.input
    checkType fn.source fn.name visible fn.output
    for ref in fn.body.flatMap OwnStmt.references do
      checkReference fn.source fn.name visible ref
  for fn in functions do
    for callee in fn.calls do
      checkReference fn.source fn.name visible (.array callee)
  return ({
    visible := loaded.visible.insert path visible
    functions := functions.reverse.map (path, ·) ++ loaded.functions
    types := types.reverse.map (fun type => { type with origin := path.toString }) ++ loaded.types
    owners := owners.reverse.map (path, ·) ++ loaded.owners
  }, visible)

private def Loaded.origins (loaded : Loaded) : List (FilePath × String) :=
  (loaded.functions.map fun (file, fn) => (file, fn.name)) ++
    (loaded.owners.map fun (file, fn) => (file, fn.name))

private def Loaded.linkPool (loaded : Loaded) (pool : Pool) : Pool :=
  { pool with
    imports := []
    functions := loaded.functions.reverse.map Prod.snd ++ pool.functions
    types := loaded.types.reverse ++ pool.types
    owners := loaded.owners.reverse.map Prod.snd ++ pool.owners }

/-- Retain canonical source paths so tools can distinguish identically named
    functions in separate programs. Only library functions have entries. -/
def loadWithOrigins (path : FilePath) : IO (List Decl × Driver × List (FilePath × String)) := do
  if path.extension == some "vlib" then
    let (loaded, _) ← loadLibrary (← IO.FS.realPath path) [] {}
    let pool := loaded.linkPool { steps := 0, cells := 0, slots := 0, frames := 0, body := [] }
    return ([], .pool pool, loaded.origins)
  let (decls, driver) ← readParsed path parseFile
  let .pool pool := driver | return (decls, driver, [])
  let pool := { pool with
    owners := pool.owners.map fun fn => { fn with source.path := path.toString }
    functions := pool.functions.map fun fn => { fn with source.path := path.toString } }
  if pool.imports.isEmpty then return (decls, .pool pool, [])
  let canonical ← IO.FS.realPath path
  let mut loaded : Loaded := {}
  for name in pool.imports do
    let (next, _) ← loadLibrary (← importPath canonical name) [] loaded
    loaded := next
  return (decls, .pool (loaded.linkPool pool), loaded.origins)

/-- Parse a program and resolve each library once in dependency order. -/
def load (path : FilePath) : IO (List Decl × Driver) := do
  let (decls, driver, _) ← loadWithOrigins path
  return (decls, driver)

end V.Library
