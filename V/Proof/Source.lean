import V.Refinement

namespace V.Named

/-- A library and its dependencies, in dependency order with the root last.
Each quoted `use` path is relative (no leading slash) and names a file
exactly as listed here, without filesystem access or path normalization. -/
structure Source where
  root : String
  files : List (String × String)

namespace Source

def single (source : String) : Source := ⟨"entry", [("entry", source)]⟩

instance : Coe String Source := ⟨single⟩

private def parseFile (file : String × String) : Option Modules.SourceFile := do
  let .ok tokens := Scalar.lex file.2 | none
  let .ok (deps, body) := (Modules.imports (·.toString.startsWith "/")).run tokens | none
  return ⟨⟨file.1⟩, deps, body, {}⟩

/-- Root tokens after the `use` declarations. This lexical view does not
check dependencies or establish that a declaration is exported. -/
def body? (src : Source) : Option (List String) := do
  let root ← src.files.getLast?
  guard (root.1 == src.root)
  return (← parseFile root).tokens

/-- Keep the single-file case definitionally equal to `embeddedLibrary`.
The ordinary module checker rejects duplicate paths, missing or forward
dependencies (including cycles), and pools in any imported file. -/
def project (src : Source) : Option Modules.Project :=
  match src with
  | ⟨"entry", [("entry", source)]⟩ => embeddedLibrary source
  | _ => do
    let some files := src.files.mapM parseFile | none
    let p ← (Modules.elaborate files).toOption
    if p.path.toString == src.root && p.tail.isEmpty then some p else none

def procedure (src : Source) (key : String) : Option Procedure := do
  (← src.project).procs.find? (·.key == key)

end Source
end V.Named
