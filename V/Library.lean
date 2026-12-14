import V.Parser
import V.Linear

namespace V

/-- All array functions referenced by a statement, in source order. -/
def ArrayStmt.calls : ArrayStmt → List String
  | .call fn .. | .tryCall fn .. | .forward fn .. | .prefixes _ _ _ fn => [fn]
  | .ifLength _ _ below full => below.flatMap ArrayStmt.calls ++ full.flatMap ArrayStmt.calls
  | .each _ _ body _ _ | .drain _ _ _ _ _ _ body => body.flatMap ArrayStmt.calls
  | .guardEq .. | .reserve .. | .mac .. | .push .. | .set .. | .emit .. | .ret ..
  | .commit .. | .partition .. | .indexed .. | .descend .. | .ascend .. | .atIndex .. => []

def ArrayFn.calls (fn : ArrayFn) : List String :=
  fn.contract.toList.map (·.target) ++ fn.body.flatMap ArrayStmt.calls

end V

namespace V.Library

open System

private structure Visible where
  types : List String := []
  owners : List String := []
  arrays : List String := []

private def Visible.includeImports (localNames imported : Visible) : Visible where
  types := (localNames.types ++ imported.types).eraseDups
  owners := (localNames.owners ++ imported.owners).eraseDups
  arrays := (localNames.arrays ++ imported.arrays).eraseDups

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

private def checkType (path : FilePath) (decl : String) (visible : Visible)
    (shape : OwnShape) : IO Unit := do
  for name in shape.names do
    unless Linear.primitives.any (·.name == name) || visible.types.contains name do
      throw (IO.userError s!"{path}: in {decl}: linear type '{name}' is not visible in this library")

private def checkOwnerBody (path : FilePath) (owner : String) (visible : Visible)
    (stmt : OwnStmt) : IO Unit := do
  match stmt with
  | .call _ fn _ =>
    unless visible.owners.contains fn do
      throw (IO.userError s!"{path}: in {owner}: ownership function '{fn}' is not visible in this library")
  | .borrow fn _ | .borrowInto _ fn _ _ =>
    unless visible.arrays.contains fn do
      throw (IO.userError s!"{path}: in {owner}: array function '{fn}' is not visible in this library")
  | .wrap typeName _ => checkType path owner visible typeName
  | .focus _ body =>
    for child in body do checkOwnerBody path owner visible child
  | .ifZero _ yes no | .scratch yes no =>
    for child in yes do checkOwnerBody path owner visible child
    for child in no do checkOwnerBody path owner visible child
  | .cases _ arms =>
    for arm in arms do
      for child in arm.2 do
        checkOwnerBody path owner visible child
  | _ => pure ()
termination_by sizeOf stmt
decreasing_by
  · have := List.sizeOf_lt_of_mem ‹child ∈ body›
    simp; omega
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹child ∈ yes›; simp; omega)
    | (have := List.sizeOf_lt_of_mem ‹child ∈ no›; simp; omega)
    | skip
  · have hArm := List.sizeOf_lt_of_mem ‹arm ∈ arms›
    have hChild := List.sizeOf_lt_of_mem ‹child ∈ arm.2›
    cases arm
    simp_all
    omega

private partial def loadLibrary (path : FilePath) (active : List FilePath)
    (loaded : Loaded) : IO (Loaded × Visible) := do
  if active.contains path then
    let cycle := String.intercalate " -> " ((path :: active).reverse.map FilePath.toString)
    throw (IO.userError s!"library import cycle: {cycle}")
  if let some visible := loaded.visible[path]? then
    return (loaded, visible)
  let (imports, types, owners, functions) ← readParsed path parseModule
  let mut loaded := loaded
  let mut visible : Visible := {
    types := types.map (·.name)
    owners := owners.map (·.name)
    arrays := functions.map (·.name)
  }
  for dependency in imports do
    let (next, names) ← loadLibrary (← importPath path dependency) (path :: active) loaded
    loaded := next
    visible := visible.includeImports names
  for type in types do
    for (_, payload) in type.cases do
      checkType path type.name visible payload
  for fn in owners do
    checkType path fn.name visible fn.input
    checkType path fn.name visible fn.output
    for stmt in fn.body do
      checkOwnerBody path fn.name visible stmt
  for fn in functions do
    for callee in fn.calls do
      unless visible.arrays.contains callee do
        throw (IO.userError s!"{path}: in {fn.name}: array function '{callee}' is not visible in this library")
  return ({
    visible := loaded.visible.insert path visible
    functions := functions.reverse.map (path, ·) ++ loaded.functions
    types := types.reverse.map (fun type => { type with origin := path.toString }) ++ loaded.types
    owners := owners.reverse.map (fun fn => (path, { fn with origin := path.toString })) ++ loaded.owners
  }, visible)

private def Loaded.origins (loaded : Loaded) : List (FilePath × String) :=
  (loaded.functions.map fun (file, fn) => (file, fn.name)) ++
    (loaded.owners.map fun (file, fn) => (file, fn.name))

/-- Retain canonical source paths so tools can distinguish identically named
    functions in separate programs. Only library functions have entries. -/
def loadWithOrigins (path : FilePath) : IO (List Decl × Driver × List (FilePath × String)) := do
  if path.extension == some "vlib" then
    let (loaded, _) ← loadLibrary (← IO.FS.realPath path) [] {}
    return ([], .pool {
      steps := 0, cells := 0, slots := 0, frames := 0, body := []
      functions := loaded.functions.reverse.map Prod.snd
      types := loaded.types.reverse
      owners := loaded.owners.reverse.map Prod.snd
    }, loaded.origins)
  let (decls, driver) ← readParsed path parseFile
  let .pool pool := driver | return (decls, driver, [])
  if pool.imports.isEmpty then return (decls, driver, [])
  let canonical ← IO.FS.realPath path
  let mut loaded : Loaded := {}
  for name in pool.imports do
    let (next, _) ← loadLibrary (← importPath canonical name) [] loaded
    loaded := next
  let functions := loaded.functions.reverse.map Prod.snd ++ pool.functions
  let types := loaded.types.reverse ++ pool.types
  let owners := loaded.owners.reverse.map Prod.snd ++ pool.owners
  return (decls, .pool { pool with imports := [], functions, types, owners }, loaded.origins)

/-- Parse a program and resolve each library once in dependency order. -/
def load (path : FilePath) : IO (List Decl × Driver) := do
  let (decls, driver, _) ← loadWithOrigins path
  return (decls, driver)

end V.Library
