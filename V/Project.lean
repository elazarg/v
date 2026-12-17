import V.Pool
import V.Resume

/-! Elaboration of the import graph. Procedures close over the exact
typed code that was visible in their own module. The export list controls
visibility to clients without changing the code inside the module. -/
namespace V.Modules
open System (FilePath)
open Named (Procedure)

/-- A binding always carries its definition and defining module together.
In a checked registry each canonical module is elaborated exactly once. -/
inductive Definition where
  | word (f : Scalar.Helper)
  | loan (f : Loan.Func)
  | stream (f : Stream.Func)
  | proc (p : Procedure)
  | owner (tag : String) (repr : Static.Kind) (measures : Named.Measures)
      (methods : Option Named.Resumption)

def Definition.key : Definition → String
  | .word f => f.name
  | .loan f => f.name
  | .stream f => f.name
  | .proc p => p.key
  | .owner tag .. => tag

structure Binding where
  origin : FilePath
  decl : Definition

structure Scope where
  entries : List Binding := []

def Scope.find? (s : Scope) (key : String) : Option Binding :=
  s.entries.find? fun b => b.decl.key == key

/-- Only diamonds in the same elaboration can share a binding. -/
private def Scope.merge (dst src : Scope) : Except String Scope := do
  let mut extra := []
  for b in src.entries do
    if let some old := dst.find? b.decl.key then
      if old.origin != b.origin then throw s!"ambiguous import '{b.decl.key}'"
    else
      extra := b :: extra
  if dst.entries.length + extra.length > maxNames then throw "too many visible definitions"
  return ⟨dst.entries ++ extra.reverse⟩

/-- Category-specific views for the existing typed elaborators. -/
def Scope.lib (s : Scope) : Library where
  words := s.entries.filterMap fun b => match b.decl with | .word f => some f | _ => none
  loans := s.entries.filterMap fun b => match b.decl with | .loan f => some f | _ => none
  streams := s.entries.filterMap fun b => match b.decl with | .stream f => some f | _ => none

def Scope.procs (s : Scope) : List Procedure :=
  s.entries.filterMap fun b => match b.decl with | .proc f => some f | _ => none

def Scope.ownerTypes (s : Scope) (home : FilePath) : Named.Types :=
  s.entries.foldr (init := {}) fun b ts =>
    match b.decl with
    | .owner tag k ms r =>
      { entries := (tag,k) :: ts.entries
        owned := if b.origin == home then tag :: ts.owned else ts.owned
        published := (tag,ms) :: ts.published
        resumptions := match r with
          | some methods => (tag,methods) :: ts.resumptions
          | none => ts.resumptions }
    | _ => ts

structure Project extends Scope where
  path : FilePath
  tail : List String := []
  site : Site := {}

def Project.types (p : Project) := p.ownerTypes p.path

private def up {α : Type} (r : Except String α) : Except String (ULift.{1} α) :=
  match r with
  | .ok x => .ok ⟨x⟩
  | .error e => .error e

/-- A cancellation must relinquish its handle even when another
nominal owner could hide one from the public projection syntax. -/
private def containsHandle (tag : String) : Static.Kind → Bool
  | .sealed name repr => name == tag || containsHandle tag repr
  | .pair a b | .sum a b => containsHandle tag a || containsHandle tag b
  | _ => false

/-- A re-export carries both original methods with the handle. Local names
have no imported origin, and cannot stand in for an imported method. -/
private def checkProtocols (ts : Named.Types) (ps : List Procedure)
    (scope : Scope) (selected : List String) : Except String Unit := do
  for (tag,r) in ts.resumptions do
    let some k := ts.entries.lookup tag | throw s!"unknown resumable owner '{tag}'"
    for (role,key) in [("resume",r.resume),("cancel",r.cancel)] do
      let some p := ps.find? (·.key == key)
        | throw s!"missing {role} procedure '{key}' for '{tag}'"
      if (scope.find? key).map Binding.origin != (scope.find? tag).map Binding.origin then
        throw s!"{role} procedure '{key}' must be defined with '{tag}'"
      if selected.contains tag && !selected.contains key then
        throw s!"export {role} procedure '{key}' with resumable owner '{tag}'"
      unless p.signature.takes (.sealed tag k) do
        throw s!"{role} procedure '{key}' must take '{tag}' first, followed only by words"
      if key == r.cancel then
        unless p.params.length == 1 do throw s!"cancel procedure '{key}' must take only '{tag}'"
        if p.results.any (containsHandle tag ·.2) then
          throw s!"cancel procedure '{key}' cannot return '{tag}'"

private def link (cache : List (FilePath × Project)) (file : SourceFile) :
    Except String Project := do
  let mut scope : Scope := {}
  for dep in file.imports do
    let some p := cache.lookup dep | throw "missing dependency"
    scope ← scope.merge p.toScope
  let imported := scope.ownerTypes file.path
  let ps := scope.procs
  let ⟨visible,tokens⟩ ← up (exports.run file.tokens file.site.report)
  if tokens.head? == some "export" then throw (file.site.report tokens "duplicate export list")
  let ⟨ts,tokens⟩ ← up ((Named.types imported.entries imported.published imported.resumptions).run
    tokens (file.site.nested 1).report)
  if tokens.head? == some "export" then
    throw (file.site.report tokens (if visible.isSome then "duplicate export list"
      else "export list must precede declarations"))
  let ⟨lib,rest⟩ ← up (parse scope.lib tokens file.site)
  for p in ps do
    if lib.names.contains p.key then throw s!"duplicate function '{p.key}'"
  let (allProcs,tail) ← Named.procedures lib rest ps ts file.site
  if !tail.isEmpty && tail.head? != some "pool" then
    throw (file.site.report tail "expected a procedure or pool")
  let functions := lib.names ++ allProcs.map (·.key)
  for (key,_) in ts.entries do
    if functions.contains key then throw s!"owner type '{key}' conflicts with a function"
  let declarations := lib.words.map Definition.word ++ lib.loans.map Definition.loan ++
    lib.streams.map Definition.stream ++ allProcs.map Definition.proc ++
    ts.entries.map (fun (tag,k) => Definition.owner tag k (ts.measures tag) (ts.resumption tag))
  let keys := declarations.map Definition.key
  if keys.length > maxNames then throw "too many visible definitions"
  let selected := visible.getD keys
  let ⟨_⟩ ← up (checkProtocols ts allProcs scope selected)
  for key in selected do
    unless keys.contains key do throw s!"unknown export '{key}'"
  if !tail.isEmpty && visible.isSome then throw "an export list belongs in a library"
  -- No filtering during elaboration. Imported definitions retain their
  -- original bindings when selected for re-export.
  let mut publicBindings := []
  for d in declarations do
    if selected.contains d.key then
      if let .proc f := d then
        unless (f.params ++ f.results).all (Named.visible selected ·.2) do
          throw s!"export the owner types in the signature of '{f.key}'"
      publicBindings := (scope.find? d.key).getD ⟨file.path,d⟩ :: publicBindings
  return ⟨⟨publicBindings.reverse⟩,file.path,tail,file.site⟩

abbrev Registry := List (FilePath × Project)

/-- One elaboration per canonical source in dependency order. Compute the
longest path for each node even when a shorter path reached it first. -/
def registry (files : List SourceFile) : Except String Registry := do
  if files.length > maxFiles then throw s!"more than {maxFiles} source files"
  let root := files.getLast?.map (·.path)
  let mut cache := []
  let mut depths : List (FilePath × Nat) := []
  for file in files do
    if (depths.lookup file.path).isSome then throw "duplicate source path"
    let depth := file.imports.foldl (fun n dep => max n ((depths.lookup dep).getD 0 + 1)) 1
    if depth > 32 then throw "import nesting exceeds 32 files"
    let p ← (link cache file).mapError (file.site.report file.tokens)
    if !p.tail.isEmpty && some file.path != root then
      throw s!"imported '{file.path.fileName.getD "source"}' contains a pool"
    cache := (file.path,p)::cache
    depths := (file.path,depth)::depths
  return cache

def elaborate (files : List SourceFile) : Except String Project := do
  let (_,root)::_ ← registry files | throw "empty dependency graph"
  return root

/-- Lightweight interface for checking library exports without running a pool. -/
def read (path : FilePath) : IO (Except String (Library × List String)) := do
  match ← graph path with
  | .error e => return .error e
  | .ok files =>
    match elaborate files with
    | .error e => return .error e
    | .ok root => return .ok (root.lib, root.tail)

end V.Modules
