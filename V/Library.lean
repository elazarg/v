import V.LibraryScope

namespace V.Library

open System

structure UnitSource where
  path : FilePath
  source : Parser.Preamble
  scope : Scope

private structure Loaded where
  surfaces : Std.HashMap FilePath Scope := {}
  /-- Reverse topological order, so that prepending during the final
      link places dependencies before the functions using them. -/
  units : List UnitSource := []

private def readParsed (path : FilePath) (parseSource : String → Except String α) : IO α := do
  let source ← try IO.FS.readFile path
    catch err => throw (IO.userError s!"{path}: {err}")
  match parseSource source with
  | .ok parsed => return parsed
  | .error msg => throw (IO.userError (sourceError path.toString msg))

private def importPath (importer : FilePath) (name : String) : IO FilePath := do
  let relative : FilePath := ⟨name⟩
  unless relative.isRelative && relative.extension == some "vlib" do
    throw (IO.userError s!"{importer}: expected a relative .vlib import, found '{name}'")
  let path := (importer.parent.getD ".") / relative
  try IO.FS.realPath path
  catch err => throw (IO.userError s!"{importer}: cannot resolve import '{name}' ({path}): {err}")

private def checked (path : FilePath) (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error msg => throw (IO.userError (sourceError path.toString msg))

mutual
  private partial def loadLibrary (path : FilePath) (active : List FilePath)
      (loaded : Loaded) : IO (Loaded × Scope) := do
    if active.contains path then
      let cycle := String.intercalate " -> " ((path :: active).reverse.map FilePath.toString)
      throw (IO.userError s!"library import cycle: {cycle}")
    if let some surface := loaded.surfaces[path]? then return (loaded, surface)
    if active.length ≥ Parser.nestingLimit then
      throw (IO.userError s!"{path}: import depth exceeds {Parser.nestingLimit} libraries")
    let source ← readParsed path parseModuleSource
    let (loaded, imports) ← loadImports path (path :: active) loaded source.imports
    let scope ← checked path (imports.extend loaded.surfaces.size source)
    -- Bind in the defining scope. A later import cannot capture a private
    -- word call or retroactively supply a missing helper.
    let functions ← checked path (source.functions.mapM scope.words.bindArray)
    let owners ← checked path (source.owners.mapM scope.words.bindOwner)
    let source := { source with functions, owners }
    let surface ← checked path (scope.surface source.exports)
    return (⟨loaded.surfaces.insert path surface, ⟨path, source, scope⟩ :: loaded.units⟩, surface)

  private partial def loadImports (path : FilePath) (active : List FilePath)
      (loaded : Loaded) (imports : List String) : IO (Loaded × Scope) := do
    let mut loaded := loaded
    let mut visible := ({} : Scope)
    for name in imports do
      let (next, surface) ← loadLibrary (← importPath path name) active loaded
      loaded := next
      visible ← checked path (visible.merge surface)
    return (loaded, visible)
end

/-- Only after seeing every import route can the linker decide whether
    a particular declaration has a public spelling in this program. -/
private def Loaded.linkPool (loaded : Loaded) (root : Scope) (pool : Pool) :
    Pool × List (FilePath × String) := Id.run do
  let mut pool := { pool with imports := [] }
  let mut origins := []
  for unit in loaded.units do
    let names := unit.scope.names root
    let path := unit.path.toString
    let functions := unit.source.functions.map fun f =>
      { names.renameArray f with source.path := path }
    let owners := unit.source.owners.map fun f =>
      { names.renameOwner f with source.path := path, origin := path }
    let types := unit.source.types.map fun t => { names.renameType t with origin := path }
    origins := functions.map (unit.path, ·.name) ++ owners.map (unit.path, ·.name) ++ origins
    pool := { pool with
      functions := functions ++ pool.functions
      types := types ++ pool.types
      owners := owners ++ pool.owners }
  return (pool, origins)

/-- Backends need the defining scope to resolve private word calls. Keep that
    scope and its declarations from the same parse as the linked pool. -/
structure Bundle where
  pool : Pool
  origins : List (FilePath × String)
  units : List UnitSource

def loadBundle (path : FilePath) : IO Bundle := do
  unless path.extension == some "vlib" do throw (IO.userError "expected a .vlib library")
  let (loaded, root) ← loadLibrary (← IO.FS.realPath path) [] {}
  let (pool, origins) := loaded.linkPool root
    { steps := 0, cells := 0, slots := 0, frames := 0, body := [], wordPrices := root.words.prices }
  return ⟨pool, origins, loaded.units.reverse⟩

/-- Retain canonical source paths so tools can distinguish identically named
    functions in separate programs. Only library functions have entries. -/
def loadWithOrigins (path : FilePath) : IO (List Decl × Driver × List (FilePath × String)) := do
  if path.extension == some "vlib" then
    let bundle ← loadBundle path
    return ([], .pool bundle.pool, bundle.origins)
  let (decls, driver) ← readParsed path parseFile
  let .pool pool := driver | return (decls, driver, [])
  let pool := { pool with
    owners := pool.owners.map fun fn => { fn with source.path := path.toString }
    functions := pool.functions.map fun fn => { fn with source.path := path.toString } }
  if pool.imports.isEmpty then return (decls, .pool pool, [])
  let canonical ← IO.FS.realPath path
  let (loaded, root) ← loadImports canonical [] {} pool.imports
  let pool ← checked path (root.words.bindPool pool (fun name => root.arrays[name]?.map (·.readers))
    (independentErrors pool.types pool.functions pool.owners))
  let (pool, origins) := loaded.linkPool root pool
  return (decls, .pool pool, origins)

/-- Parse a program and resolve each library once in dependency order. -/
def load (path : FilePath) : IO (List Decl × Driver) := do
  let (decls, driver, _) ← loadWithOrigins path
  return (decls, driver)

end V.Library
