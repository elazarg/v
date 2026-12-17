import V.Project

/-!
# Public declarations

Render the signatures retained after module resolution. In particular, a
procedure's client, replacement check and next-turn quote all refer to the
same Signature. No renderer needs to open a sealed representation.
-/
namespace V

def Named.Signature.heading (sig : Named.Signature) : String :=
  let fields := fun (xs : Named.Fields) =>
    String.intercalate ", " (xs.map fun (key,ty) => s!"{Named.typeName ty} {key}")
  s!"{sig.key}({fields sig.params}) returns ({fields sig.results})"

namespace Modules

/-- The compact listing retains its price line for consumers that extract
bounds. The author view puts the declaration first and omits field counts. -/
structure PublicDecl where
  heading : String
  price : String := ""
  ensures : List String := []
  summary : String := ""

def PublicDecl.render (d : PublicDecl) (compact : Bool) : String :=
  let header := if d.price.isEmpty then d.heading
    else if compact then s!"{d.summary} {d.price}\n  signature {d.heading}"
    else s!"{d.heading}\n  {d.price}"
  String.intercalate "\n" (header :: d.ensures.map fun e => "  ensures " ++ e)

def PublicDecl.proc (sig : Named.Signature) : PublicDecl :=
  { heading := "proc " ++ sig.heading
    price := sig.bill.describe
    ensures := sig.clauses.map Fact.Clause.describe
    summary := s!"proc {sig.key} inputs={sig.params.length} outputs={sig.results.length}" }

private def wordFields (params : List String) := params.map ("word " ++ ·)

private def arrayHeading (kw name target : String) (readers params : List String)
    (returnsWord : Bool) :=
  let fields := ["mut array " ++ target] ++ readers.map ("array " ++ ·) ++ wordFields params
  s!"{kw} {name}({String.intercalate ", " fields})" ++ if returnsWord then " returns word" else ""

def Project.declarations (p : Project) : List PublicDecl :=
  let ts := p.types
  let lib := p.lib
  let owners := ts.entries.reverse.map fun (tag,_) => { heading := ts.describe tag : PublicDecl }
  let words := lib.words.map fun f =>
    { heading := s!"fn {f.name}({String.intercalate ", " (wordFields f.params)}) returns word"
      price := s!"steps={f.cost} result<={f.upper}{f.exactText}"
      summary := "word " ++ f.name : PublicDecl }
  let loans := lib.loans.map fun f =>
    { heading := arrayHeading "fn" f.name f.target f.readers f.params f.returnsWord
      price := s!"steps={f.formula}"
      summary := "loan " ++ f.name : PublicDecl }
  let streams := lib.streams.map fun f =>
    { heading := arrayHeading "stream" f.name f.target f.readers f.params f.returnsWord
      price := s!"pass_steps={f.formula} width={f.widthFormula}"
      summary := "stream " ++ f.name : PublicDecl }
  owners ++ words ++ loans ++ streams ++ p.procs.reverse.map (PublicDecl.proc ·.signature)

def Project.describe (p : Project) (compact : Bool) : String :=
  String.intercalate (if compact then "\n" else "\n\n")
    (p.declarations.map (·.render compact))

end Modules
end V
