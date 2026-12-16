import V2.Fact
import V2.Scope
import V2.ScalarParse

/-! Resolve public resource names once, in the defining module. The checker
sees paths through the typed layout. Source clients see only published labels,
even when a label selects a resource inside a private component. -/
namespace V2.Named
open Static Scalar.Parse

abbrev Measures := List (String × Fact.Path)

/-- The names of the two operations available to the next holder. -/
structure Resumption where
  resume : String
  cancel : String
  deriving DecidableEq, Repr

/-- Ownership of a representation stays local. Its named observations may
cross a module boundary together with the nominal type. -/
structure Types where
  entries : Fields := []
  owned : List String := []
  published : List (String × Measures) := []
  resumptions : List (String × Resumption) := []

def Types.measures (ts : Types) (tag : String) : Measures :=
  (ts.published.lookup tag).getD []

def Types.resumption (ts : Types) (tag : String) : Option Resumption :=
  ts.resumptions.lookup tag

def Types.describe (ts : Types) (tag : String) : String :=
  let header := "linear " ++ tag ++ String.join ((ts.measures tag).map fun (key,_) => " measure " ++ key)
  match ts.resumption tag with
  | none => header
  | some r => s!"{header} resume {r.resume} cancel {r.cancel}"

/-- Keep every public observation and pair of operations. The procedure
comparison separately checks the methods' contracts. -/
def Types.covers (new old : Types) : Bool :=
  (old.resumptions.all fun (tag,r) => new.resumption tag == some r) &&
  old.entries.all fun (tag,k) =>
    new.entries.lookup tag == some k && (old.measures tag).all fun (key,p) =>
      (new.measures tag).lookup key == some p

def Types.select (ts : Types) (keys : List String) : Types :=
  { entries := ts.entries.filter (keys.contains ·.1)
    owned := ts.owned.filter keys.contains
    published := ts.published.filter (keys.contains ·.1)
    resumptions := ts.resumptions.filter (keys.contains ·.1) }

private structure Projection where
  path : Fact.Path
  text : String
  isTag : Bool := false

/-- A sum can only be inspected in a result. Reaching a sealed owner ends
structural navigation. A named measure already has a complete resolved path. -/
private def project (ts : Types) (k : Kind) (result : Bool) : Parser Projection := do
  let mut ty := k
  let mut dirs : Fact.Path := []
  let mut labels := []
  for _ in [:64] do
    let key ← name
    labels := key :: labels
    match ty with
    | .pair a b =>
      match key with
      | "first" => ty := a; dirs := .fst :: dirs
      | "second" => ty := b; dirs := .snd :: dirs
      | _ => throw s!"expected 'first' or 'second' on a product, found '{key}'"
      expect "."
    | .sum a b =>
      unless result do throw "sum selectors are allowed only on procedure results"
      match key with
      | "left" => ty := a; dirs := .inl :: dirs
      | "right" => ty := b; dirs := .inr :: dirs
      | _ => throw s!"expected 'left' or 'right' on a sum, found '{key}'"
      unless ← accept "." do
        return ⟨dirs.reverse, String.intercalate "." labels.reverse, true⟩
    | _ =>
      let suffix ← match ty with
        | .sealed tag _ => do
          let some p := (ts.measures tag).lookup key
            | throw s!"'{tag}' has no public measure '{key}'"
          pure p
        | .buffer => do
          unless key == "spare" do throw s!"expected 'spare' on an array, found '{key}'"
          pure []
        | .pending => do
          unless key == "width" do throw s!"expected 'width' on a pending reservation, found '{key}'"
          pure []
        | _ => throw s!"no resource measure '{key}' on this type"
      if ← accept "." then throw s!"cannot project through measure '{key}'"
      return ⟨dirs.reverse ++ suffix, String.intercalate "." labels.reverse, false⟩
  throw "resource projection exceeds 64 components"

def measureFields (ts : Types) (k : Kind) : Parser Measures := do
  let mut resolved : Measures := []
  for _ in [:65] do
    unless ← accept "measure" do return resolved.reverse
    let key ← name
    if ["first","second","left","right","spare","width","measure","ensures"].contains key then
      throw s!"reserved measure name '{key}'"
    if (resolved.lookup key).isSome then throw s!"duplicate measure '{key}'"
    expect "="
    let p ← project ts k false
    resolved := (key,p.path) :: resolved
  throw "more than 64 public measures"

/-- The context layout is a right-nested product ending in unit. -/
private def field (xs : Fields) (key role : String) : Parser (Kind × Fact.Path) := do
  let mut dirs := []
  for (other,ty) in xs do
    if key == other then return (ty, dirs ++ [.fst])
    dirs := Fact.Dir.snd :: dirs
  throw s!"unknown procedure {role} '{key}'"

private def inputAmount (ts : Types) (params : Fields) (key : String) (allowWord : Bool) :
    Parser (Fact.Path × String) := do
  let (k,base) ← field params key "input"
  if k == .word then
    unless allowWord do throw "a guard requires an input owner measure"
    if ← accept "." then throw s!"word input '{key}' has no resource measures"
    return (base, key)
  expect "."
  let p ← project ts k false
  return (base ++ p.path, key ++ "." ++ p.text)

private def lowerBound (ts : Types) (params : Fields) : Parser (Fact.Term × String) := do
  let key ← pop
  unless Scalar.isName key do
    let some n := Scalar.word? key | throw s!"expected a word literal or input measure, found '{key}'"
    return (.lit n.toNat, toString n.toNat)
  let (path,label) ← inputAmount ts params key true
  return (.ref path, label)

private def exitGuard (ts : Types) (params : Fields) : Parser (Option Fact.Guard) := do
  unless ← accept "when" do return none
  let (path,label) ← inputAmount ts params (← name) false
  expect ">="
  let value ← pop
  let some n := Scalar.word? value | throw s!"expected a guard threshold literal, found '{value}'"
  return some ⟨path, n.toNat, label⟩

private def clause (ts : Types) (params results : Fields) : Parser Fact.Clause := do
  let key ← name
  let (k,base) ← field results key "result"
  expect "."
  let p ← project ts k true
  let label := key ++ "." ++ p.text
  if p.isTag then
    if ← accept ">=" then throw s!"'{label}' is a tag, expected a resource measure"
    return ⟨base ++ p.path, none, label, ← exitGuard ts params⟩
  expect ">="
  let (term,text) ← lowerBound ts params
  if ← accept "when" then throw "only an exit tag can have a 'when' guard"
  return ⟨base ++ p.path, some term, label ++ " >= " ++ text, none⟩

/-- Read the zero or more clauses preceding the procedure body. -/
def postconditions (ts : Types) (params results : Fields) : Parser (List Fact.Clause) := do
  let mut clauses := []
  for _ in [:65] do
    unless ← accept "ensures" do return clauses.reverse
    clauses := (← clause ts params results) :: clauses
  throw "more than 64 procedure postconditions"

end V2.Named
