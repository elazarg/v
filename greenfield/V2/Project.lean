import V2.Pool
import V2.Resume

/-! Elaboration of the import graph. Procedures close over the exact
typed code that was visible in their own module. The export list controls
visibility to clients without changing the code inside the module. -/
namespace V2.Modules
open System (FilePath)
open Named (Procedure)

structure Project where
  linked : Linked := {}
  procs : List Procedure := []
  tail : List String := []
  types : Named.Types := {}
  site : Site := {}

def Project.lib (p : Project) := p.linked.lib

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
    (scope : Linked) (selected : List String) : Except String Unit := do
  for (tag,r) in ts.resumptions do
    let some k := ts.entries.lookup tag | throw s!"unknown resumable owner '{tag}'"
    for (role,key) in [("resume",r.resume),("cancel",r.cancel)] do
      let some p := ps.find? (·.key == key)
        | throw s!"missing {role} procedure '{key}' for '{tag}'"
      if scope.origins.lookup key != scope.origins.lookup tag then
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
  let mut scope : Linked := {}
  let mut ps : List Procedure := []
  let mut entries : Named.Fields := []
  let mut measures : List (String × Named.Measures) := []
  let mut protocols : List (String × Named.Resumption) := []
  for dep in file.imports do
    let some p := cache.lookup dep | throw "missing dependency"
    let imported := p.types.entries.filter (fun e => (scope.origins.lookup e.1).isNone)
    entries := entries ++ imported
    measures := measures ++ imported.map (fun (tag,_) => (tag, p.types.measures tag))
    protocols := protocols ++ p.types.resumptions.filter (fun e => (scope.origins.lookup e.1).isNone)
    let more := p.procs.filter fun f => (scope.origins.lookup f.key).isNone
    let ⟨combined⟩ ← up (merge scope p.linked)
    scope := combined
    ps := ps ++ more
  let ⟨visible,tokens⟩ ← up (exports.run file.tokens)
  if tokens.head? == some "export" then throw "duplicate export list"
  let ⟨ts,tokens⟩ ← up ((Named.types entries measures protocols).run tokens (file.site.nested 1).report)
  let ⟨lib,rest⟩ ← up (parse scope.lib tokens file.site)
  for p in ps do
    if lib.names.contains p.key then throw s!"duplicate function '{p.key}'"
  let (allProcs,tail) ← Named.procedures lib rest ps ts file.site
  let functions := lib.names ++ allProcs.map (·.key)
  for (key,_) in ts.entries do
    if functions.contains key then throw s!"owner type '{key}' conflicts with a function"
  let keys := functions ++ ts.entries.map Prod.fst
  if keys.length > 256 then throw "too many visible definitions"
  let selected := visible.getD keys
  let ⟨_⟩ ← up (checkProtocols ts allProcs scope selected)
  for key in selected do
    unless keys.contains key do throw s!"unknown export '{key}'"
  if !tail.isEmpty && visible.isSome then throw "an export list belongs in a library"
  let origins := selected.map fun key => (key, (scope.origins.lookup key).getD file.path)
  let publicProcs := allProcs.filter (selected.contains ·.key)
  for f in publicProcs do
    unless (f.params ++ f.results).all (Named.visible selected ·.2) do
      throw s!"export the owner types in the signature of '{f.key}'"
  return ⟨⟨lib.select selected,origins⟩,publicProcs,tail,ts.select selected,file.site⟩

abbrev Registry := List (FilePath × Project)

/-- Check the actual export set of a replacement. Rebuild every
dependent so the new provider's actual code and charges reach the client. -/
def registry (files : List SourceFile) (replacement : Option (FilePath × Project) := none) :
    Except String Registry := do
  let mut cache := []
  for file in files do
    let check := fun () => (link cache file).mapError (file.site.report file.tokens)
    let p ← match replacement with
      | some (key,provider) =>
        if key == file.path then pure provider else check ()
      | none => check ()
    if !p.tail.isEmpty && file.path != (files.getLast?.map (·.path)).getD file.path then
      throw s!"imported '{file.path.fileName.getD "source"}' contains a pool"
    cache := (file.path,p)::cache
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

end V2.Modules
