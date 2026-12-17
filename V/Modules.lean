import V.Diagnostic
import V.Scalar
import V.Stream
import V.Loan

/-!
# Source libraries

Every file is elaborated in its own import scope. Private helper bodies are
already resolved before export filtering. A shared dependency is checked once
and keeps its defining path when re-exported.
-/
namespace V.Modules

open System (FilePath)

structure Library where
  words : List Scalar.Helper := []
  loans : List Loan.Func := []
  streams : List Stream.Func := []

def Library.names (lib : Library) : List String :=
  lib.words.map (·.name) ++ lib.loans.map (·.name) ++ lib.streams.map (·.name)

/-- Keep the public price first. A second line gives the current body
estimate when an explicit budget or a nested one leaves room. -/
private def stepListing (header : String) (published inferred : Nat) : String :=
  if published == inferred then header else header ++ s!"\ninferred steps={inferred}"

def price (lib : Library) (name : String) (n : Nat) : Except String String := do
  if let some f := lib.words.find? (·.name == name) then
    return stepListing s!"word {name} steps={f.cost} result<={f.upper}{f.exactText}" f.cost f.inferred
  if let some f := lib.loans.find? (·.name == name) then
    return stepListing s!"loan {name} n={n} steps={f.cost n}" (f.cost n) (f.body.bound.eval n)
  if let some f := lib.streams.find? (·.name == name) then
    let first := s!"stream {name} n={n} pass_steps={f.cost n} width={f.width n}"
    let work := (f.body.bound true).eval n
    let words := (f.body.bound false).eval n
    if f.cost n == work && f.width n == words then return first
    return first ++ s!"\ninferred pass_steps={work} width={words}"
  throw s!"unknown function '{name}'"

def maxNames := 256

def exports : Scalar.Parse.Parser (Option (List String)) := do
  unless ← Scalar.Parse.accept "export" do return none
  let mut keys := []
  for _ in [:maxNames] do
    let key ← Scalar.Parse.name
    if keys.contains key then throw s!"duplicate export '{key}'"
    keys := key :: keys
    if ← Scalar.Parse.accept ";" then return some keys
    Scalar.Parse.expect ","
  throw s!"more than {maxNames} exports"

private def declaration (site : Site) (lib : Library) (head : String) (tail : List String) :
    Except String (Library × List String) := do
  let key :: _ := tail | throw "missing function name"
  let locate := (site.nested 1).report
  let names := lib.names
  if names.contains key then throw s!"duplicate function '{key}'"
  if names.length ≥ maxNames then throw s!"more than {maxNames} visible functions"
  if head == "stream" then
    let (f, rest) ← (Stream.parseFunc lib.words).run tail locate
    return ({ lib with streams := lib.streams ++ [f] }, rest)
  if let _ :: "(" :: "mut" :: _ := tail then
    let (f, rest) ← (Loan.Elab.function lib.words lib.loans).run tail locate
    return ({ lib with loans := lib.loans ++ [f] }, rest)
  let (f, rest) ← (Scalar.Parse.helper lib.words).run tail locate
  return ({ lib with words := lib.words ++ [f] }, rest)

/-- Elaborate only the helper declarations. Project.link owns the module
header and selects exports after checking every category of declaration. -/
def parse (lib : Library) (tokens : List String) (site : Site := {}) : Except String (Library × List String) := do
  let mut scope := lib
  let mut input := tokens
  let mut errors := #[]
  for _ in [:maxNames+1] do
    match input with
    | [] | "pool" :: _ | "proc" :: _ =>
      unless errors.isEmpty do throw (String.intercalate "\n" errors.toList)
      return (scope, input)
    | kw :: ts =>
      unless kw == "fn" || kw == "stream" do
        throw (site.report input s!"expected declaration, found '{kw}'")
      match declaration site scope kw ts with
      | .ok (after,tail) => scope := after; input := tail
      | .error e =>
        errors := errors.push (site.report input e)
        input := nextDeclaration input
        if errors.size == 8 && !input.isEmpty then
          throw (String.intercalate "\n" errors.toList ++ "\nstopped after 8 errors")
  throw "too many declarations"

def maxFiles := 64
private def maxBytes := 65536

/-- Embedded libraries can supply a platform-independent path check for
kernel reduction. The filesystem loader uses the host convention. -/
def imports (isAbsolute : FilePath → Bool := FilePath.isAbsolute) :
    Scalar.Parse.Parser (List FilePath) := do
  let mut uses := []
  for _ in [:maxFiles+1] do
    unless ← Scalar.Parse.accept "use" do return uses.reverse
    let t ← Scalar.Parse.pop
    unless t.startsWith "\"" && t.endsWith "\"" && t.utf8ByteSize > 2 do
      throw "expected a nonempty quoted import path"
    let path : FilePath := ⟨((t.drop 1).dropEnd 1).toString⟩
    if isAbsolute path || path.toString.toList.contains '\x00' then throw "invalid relative import path"
    Scalar.Parse.expect ";"
    uses := path :: uses
  throw s!"more than {maxFiles} imports"

/-- In dependency order, each canonical source occurs exactly once. -/
structure SourceFile where
  path : FilePath
  imports : List FilePath
  tokens : List String
  site : Site := {}

private abbrev Cache := List SourceFile
private abbrev Loader := StateT Cache (ExceptT String IO)

private def requireOk {α : Type} (result : Except String α) : Loader α :=
  match result with
  | .ok x => pure x
  | .error msg => throw msg

private def fileLabel (path : FilePath) := path.fileName.getD "source"

private def canonical (path : FilePath) : IO (Except String FilePath) := do
  try
    return .ok (← IO.FS.realPath path)
  catch _ =>
    return .error s!"cannot resolve '{fileLabel path}'"

/-- Both the size check and the read itself are bounded. A file changing size
during a read is rejected rather than silently parsing an incomplete prefix. -/
def readText (path : FilePath) : IO (Except String String) := do
  let label := fileLabel path
  try
    let stat ← path.metadata
    if stat.type != .file then return .error s!"expected a regular file '{label}'"
    if stat.byteSize.toNat > maxBytes then return .error s!"'{label}' exceeds {maxBytes} bytes"
    let bytes ← IO.FS.withFile path .read fun h => h.read (maxBytes+1).toUSize
    if bytes.size != stat.byteSize.toNat then return .error s!"incomplete read of '{label}'"
    let some src := String.fromUTF8? bytes | return .error s!"invalid UTF-8 in '{label}'"
    if src.contains '\x00' then return .error s!"NUL in '{label}'"
    return .ok src
  catch _ =>
    return .error s!"cannot read '{label}'"

private def load : Nat → List FilePath → FilePath → Option String → Loader FilePath
  | 0, _, _, _ => throw "import nesting exceeds 32 files"
  | fuel+1, active, path, supplied => do
    let key ← requireOk (← canonical path)
    if active.contains key then throw s!"import cycle at '{fileLabel key}'"
    let cache ← get
    if cache.any (·.path == key) then return key
    if cache.length + active.length ≥ maxFiles then throw s!"more than {maxFiles} source files"
    let src ← match supplied with
      | some src => pure src
      | none => requireOk (← readText key)
    let check := fun {α : Type} (res : Except String α) =>
      requireOk (res.mapError fun msg => s!"{fileLabel key}: {msg}")
    let site ← requireOk (Site.ofText (fileLabel key) src)
    let (paths, outer) ← check (imports.run (← check (Scalar.lex src)))
    -- An opening pool may put its imports directly inside the braces.
    let (inner,tokens) ← match outer with
      | "pool" :: _ => do
        let (hdr,body) := outer.span (· != "{")
        let _ :: body := body | throw "expected a pool body"
        let (localPaths,rest) ← check (imports.run body)
        pure (localPaths, hdr ++ ("{" :: rest))
      | _ => pure ([],outer)
    let mut deps := []
    for file in paths ++ inner do
      deps := (← load fuel (key :: active) (key.parent.getD "." / file) none) :: deps
    modify fun done => ⟨key,deps.reverse,tokens,site⟩ :: done
    return key

def graph (path : FilePath) (supplied : Option String := none) :
    IO (Except String (List SourceFile)) := do
  let result ← ((load 32 [] path supplied).run []).run
  return result.map (fun (_,files) => files.reverse)

/-- A replacement is a source-level substitution. In particular the client's
other imports and any shared dependencies of the provider are elaborated in
the same registry. This value contains no already elaborated code. -/
structure Rewire (key : FilePath) where
  target : FilePath
  files : List SourceFile
  unique : (files.map SourceFile.path).Nodup

namespace Rewire
variable {key : FilePath}

def redirect (plan : Rewire key) (path : FilePath) :=
  if path = key then plan.target else path

def sources (plan : Rewire key) : List SourceFile :=
  plan.files.map fun f => {f with imports := f.imports.map plan.redirect}

theorem unique_paths (plan : Rewire key) : (plan.sources.map SourceFile.path).Nodup := by
  simpa [sources, List.map_map, Function.comp_def] using plan.unique

/-- Every import in every surviving source is redirected, including imports
in private dependencies. All its other edges retain their original paths. -/
theorem edges (plan : Rewire key) (src : SourceFile) (mem : src ∈ plan.sources) :
    ∃ f ∈ plan.files, f.path = src.path ∧ f.tokens = src.tokens ∧
      ∀ path, path ∈ src.imports ↔
        (path = plan.target ∧ key ∈ f.imports) ∨ (path ≠ key ∧ path ∈ f.imports) := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp mem
  refine ⟨f,hf,rfl,rfl,fun path => ?_⟩
  change path ∈ f.imports.map plan.redirect ↔ _
  constructor
  · intro h
    obtain ⟨dep, hdep, rfl⟩ := List.mem_map.mp h
    by_cases e : dep = key
    · exact .inl ⟨by simp [redirect,e], e ▸ hdep⟩
    · exact .inr (by simpa [redirect,e] using And.intro e hdep)
  · rintro (h|h)
    · exact List.mem_map.mpr ⟨key, h.2, by simp [redirect,h.1]⟩
    · exact List.mem_map.mpr ⟨path, h.2, by simp [redirect,h.1]⟩

end Rewire

/-- Both inputs are in dependency order. Put the provider first, then follow
the client's live edges backwards, stopping at the replaced node and at
shared modules. The loader only returns reachable nodes, so a provider
depending on the old path would redirect a path back to itself. -/
def rewire (files provider : List SourceFile) (key : FilePath) :
    Except String (Rewire key) := do
  let some entry := files.getLast? | throw "empty client graph"
  let some target := provider.getLast? | throw "empty provider graph"
  if target.path != key && provider.any (·.path == key) then
    throw s!"replacement creates an import cycle through '{fileLabel key}'"
  let mut needed := [entry.path]
  let mut keep := []
  for file in files.reverse do
    if let some shared := provider.find? (·.path == file.path) then
      if file.imports != shared.imports || file.tokens != shared.tokens then
        throw s!"'{fileLabel file.path}' changed while loading the two graphs"
    else if file.path != key && needed.contains file.path then
      keep := file :: keep
      needed := file.imports ++ needed
  let ordered := provider ++ keep
  if h : (ordered.map SourceFile.path).Nodup then
    return ⟨target.path, ordered, h⟩
  throw "duplicate source path"

end V.Modules
