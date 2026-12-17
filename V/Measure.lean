import V.Fact
import V.Scope
import V.ScalarParse

/-! Resolve public observations once, in the defining module. The checker
sees paths through the typed layout. Source clients see only published labels,
even when a label selects a resource inside a private component. -/
namespace V.Named
open Static Scalar.Parse

/-- A sequence and its length share a path but expose different facts.
The projection kind is part of an opaque owner's public interface. -/
inductive Observation where
  | measure
  | sequence
  deriving Repr, DecidableEq

def Observation.keyword : Observation → String
  | .measure => "measure"
  | .sequence => "sequence"

abbrev Measures := List (String × Fact.Path × Observation)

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
  let fields := (ts.measures tag).map fun (key,_,obs) => s!" {obs.keyword} {key}"
  let header := "linear " ++ tag ++ String.join fields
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
  observation : Observation := .measure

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
        return ⟨dirs.reverse, String.intercalate "." labels.reverse, true, .measure⟩
    | _ =>
      let (suffix,obs) : Fact.Path × Observation ← match ty with
        | .sealed tag _ => do
          let some p := (ts.measures tag).lookup key
            | throw s!"'{tag}' has no public measure '{key}'"
          pure p
        | .buffer => match key with
          | "spare" => pure ([.fst], .measure)
          | "length" => pure ([.snd], .measure)
          | "contents" => pure ([.snd], .sequence)
          | _ => throw s!"expected 'spare', 'length' or 'contents' on an array, found '{key}'"
        | .pending => match key with
          | "width" => pure ([.fst], .measure)
          -- Before commit, spare capacity includes the reserved suffix.
          | "spare" => pure ([.snd, .fst], .measure)
          -- The initialized prefix excludes the reserved suffix.
          | "length" => pure ([.snd, .snd], .measure)
          | "contents" => pure ([.snd, .snd], .sequence)
          | _ => throw s!"expected 'width', 'spare', 'length' or 'contents' on a pending reservation, found '{key}'"
        | _ => throw s!"no resource measure '{key}' on this type"
      if ← accept "." then throw s!"cannot project through measure '{key}'"
      return ⟨dirs.reverse ++ suffix, String.intercalate "." labels.reverse, false, obs⟩
  throw "resource projection exceeds 64 components"

def measureFields (ts : Types) (k : Kind) : Parser Measures := do
  let mut resolved : Measures := []
  for _ in [:65] do
    let obs : Observation ← if ← accept "measure" then pure .measure
      else if ← accept "sequence" then pure .sequence
      else return resolved.reverse
    let key ← name
    if ["first","second","left","right","spare","width","measure","ensures"].contains key then
      throw s!"reserved measure name '{key}'"
    if (resolved.lookup key).isSome then throw s!"duplicate measure '{key}'"
    expect "="
    let p ← project ts k false
    unless p.observation == obs do
      throw s!"'{p.text}' is a {p.observation.keyword}, expected a {obs.keyword}"
    resolved := (key,p.path,obs) :: resolved
  throw "more than 64 public measures"

/-- The context layout is a right-nested product ending in unit. -/
private def field (xs : Fields) (key role : String) : Parser (Kind × Fact.Path) := do
  let mut dirs := []
  for (other,ty) in xs do
    if key == other then return (ty, dirs ++ [.fst])
    dirs := Fact.Dir.snd :: dirs
  throw s!"unknown procedure {role} '{key}'"

private def inputObservation (ts : Types) (params : Fields) (key : String) (allowWord : Bool)
    (want : Observation := .measure) :
    Parser (Fact.Path × String) := do
  let (k,base) ← field params key "input"
  if k == .word then
    if want == .sequence then throw s!"expected an input sequence, found word '{key}'"
    unless allowWord do throw "a guard requires an input owner measure"
    if ← accept "." then throw s!"word input '{key}' has no resource measures"
    return (base, key)
  expect "."
  let p ← project ts k false
  unless p.observation == want do
    throw s!"'{key}.{p.text}' is a {p.observation.keyword}, expected a {want.keyword}"
  return (base ++ p.path, key ++ "." ++ p.text)

private def boundTerm (ts : Types) (params : Fields) : Parser (Fact.Term × String) := do
  let key ← pop
  unless Scalar.isName key do
    let some n := Scalar.word? key | throw s!"expected a word literal or input measure, found '{key}'"
    return (.lit n.toNat, "")
  let (path,label) ← inputObservation ts params key true
  let op :: rest ← get | return (.ref path, label)
  unless op == "+" || op == "-" do return (.ref path, label)
  set rest
  let raw ← pop
  let some offset := Scalar.word? raw | throw s!"expected a word literal after '{op}', found '{raw}'"
  let n := offset.toNat
  let term : Fact.Term := if op == "+" then .ref path 0 n else .ref path n 0
  return (term, label)

private def comparison : Parser (Option Fact.Direction) := do
  if ← accept ">=" then return some .lower
  if ← accept "<=" then return some .upper
  return none

private def exitGuard (ts : Types) (params : Fields) : Parser (Option Fact.Guard) := do
  unless ← accept "when" do return none
  let (path,label) ← inputObservation ts params (← name) false
  let some dir ← comparison | throw s!"expected '>=' or '<=' after '{label}'"
  let value ← pop
  let some n := Scalar.word? value | throw s!"expected a guard threshold literal, found '{value}'"
  return some ⟨path, n.toNat, label, dir⟩

/-- Exact amounts expand into two ordinary inequalities. They share the
same resolved result path and input expression. -/
private def clause (ts : Types) (params results : Fields) : Parser (List Fact.Clause) := do
  let key ← name
  let (k,base) ← field results key "result"
  expect "."
  let p ← project ts k true
  let label := key ++ "." ++ p.text
  let op ← comparison
  let eq ← accept "=="
  if p.isTag then
    if op.isSome || eq then throw s!"'{label}' is a tag, expected a resource measure"
    return [⟨base ++ p.path, .tag, label, "", ← exitGuard ts params⟩]
  if p.observation == .sequence then
    unless eq && op.isNone do throw s!"expected '==' and an input sequence after '{label}'"
    let (src,input) ← inputObservation ts params (← name) false .sequence
    let next := (← get).head?
    if next == some "+" || next == some "-" then throw "arithmetic is unavailable on sequences"
    if next == some "when" then throw "only an exit tag can have a 'when' guard"
    return [⟨base ++ p.path, .contents src, label, input, none⟩]
  unless op.isSome || eq do throw s!"expected '>=', '<=' or '==' after '{label}'"
  if op.isSome && eq then throw s!"multiple comparisons after '{label}'"
  let (term,input) ← boundTerm ts params
  if ← accept "when" then throw "only an exit tag can have a 'when' guard"
  let atPath := fun bound => Fact.Clause.mk (base ++ p.path) bound label input none
  match op with
  | some .lower => return [atPath (.lower term)]
  | some .upper => return [atPath (.upper term)]
  | none => return [atPath (.lower term), atPath (.upper term)]

/-- Numeric equalities use two slots. Sequence equalities use one. -/
def postconditions (ts : Types) (params results : Fields) : Parser (List Fact.Clause) := do
  let mut clauses := []
  for _ in [:65] do
    unless ← accept "ensures" do return clauses.reverse
    clauses := (← clause ts params results).reverse ++ clauses
    if clauses.length > 64 then break
  throw "more than 64 procedure postconditions"

end V.Named
