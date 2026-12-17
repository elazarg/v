import V.Loan.Price
import V.Stream.Model

/-! Streams share the scalar lexer, word expressions and resolved helpers.
Readers resolve to fixed slots. Bindings introduced by a scan or probe are
local constants. Only explicitly declared state and local words are writable. -/
namespace V.Stream
open Scalar Scalar.Parse

private structure Scope where
  helpers : List Helper
  target : String
  readers : List String
  names : List String
  mutableWords : List String := []
  records : List String := []

private def Scope.fresh (s : Scope) (key : String) : Parser Unit := do
  if s.target == key || s.readers.contains key || s.names.contains key || s.records.contains key then
    throw s!"duplicate stream name '{key}'"

private def Scope.binder (s : Scope) : Parser (String × Scope) := do
  let key ← name
  s.fresh key
  return (key, { s with names := key :: s.names })

private def Scope.reader (s : Scope) : Parser Nat := do
  let key ← name
  let some i := s.readers.idxOf? key | throw s!"unknown stream reader '{key}'"
  return i

private def Scope.expr (s : Scope) := expression s.helpers s.names

private def Scope.declare (s : Scope) (key : String) : Parser (Block × Scope) := do
  s.fresh key
  expect "="
  let init ← s.expr
  expect ";"
  return (.step (.assign key init),
    { s with names := key :: s.names, mutableWords := key :: s.mutableWords })

private def Scope.fields (s : Scope) : Parser (Block × Scope) := do
  let record ← name
  s.fresh record
  expect "{"
  let mut scope := { s with records := record :: s.records }
  let mut body := Block.skip
  for _ in [:65] do
    if ← accept "}" then return (body, scope)
    let (init, inner) ← scope.declare (record ++ "." ++ (← name))
    scope := inner
    body := .seq body init
  throw "more than 64 stream state fields"

private def Scope.scan (s : Scope) : Parser (Scan × Scope) := do
  let (x,sx) ← s.binder
  expect "in"
  let i ← s.reader
  unless ← accept "," do return (.each i x, sx)
  let (y,sy) ← sx.binder
  expect "in"
  let j ← s.reader
  unless ← accept "prefer" do return (.zip i j x y, sy)
  let prefer ← sy.expr
  expect "as"
  let (item,inner) ← s.binder
  return (.merge i j x y prefer item, inner)

private def Scope.test (s : Scope) : Parser (Test × Scope) := do
  if ← accept "index" then
    let (x,sx) ← s.binder
    expect "="
    let e ← s.expr
    expect "in"
    return (.probe (← s.reader) e x, sx)
  return (.cond (← s.expr), s)

private def block : Nat → Scope → Bool → Parser Block
  | 0, _, _ => throw "stream blocks nested too deeply"
  | depth+1, s, result => do
    expect "{"
    let mut scope := s
    let mut body := Block.skip
    for _ in [:257] do
      match ← pop with
      | "}" =>
        if result then throw "stream needs a final word return"
        return body
      | "return" =>
        unless result do throw "unexpected stream return"
        let e ← scope.expr
        expect ";"
        expect "}"
        return .seq body (.step (.assign "$result" e))
      | "let" =>
        let (init,inner) ← scope.declare (← name)
        scope := inner
        body := .seq body init
      | "state" =>
        let (fields,inner) ← scope.fields
        scope := inner
        body := .seq body fields
      | "set" =>
        let key ← path (← name)
        unless scope.mutableWords.contains key do throw s!"'{key}' is not writable stream state"
        expect "="
        let e ← scope.expr
        expect ";"
        body := .seq body (.step (.assign key e))
      | "emit" =>
        expect scope.target
        let e ← scope.expr
        expect ";"
        body := .seq body (.step (.emit e))
      | "for" =>
        let (source,inner) ← scope.scan
        let loop ← block depth inner false
        body := .seq body (.scan source loop)
      | "if" =>
        let (g,inner) ← scope.test
        let yes ← block depth inner false
        let no ← if ← accept "else" then block depth scope false else pure .skip
        body := .seq body (.branch g yes no)
      | t => throw s!"unexpected stream statement '{t}'"
    throw "more than 256 statements in a stream block"

private def signature (target : String) : Parser (List String × List String) := do
  let mut readers := []
  let mut params := []
  for _ in [:65] do
    if ← accept ")" then return (readers.reverse, params.reverse)
    expect ","
    let kind ← pop
    let key ← name
    if key == target || readers.contains key || params.contains key then
      throw s!"duplicate stream parameter '{key}'"
    match kind with
    | "array" =>
      unless params.isEmpty do throw "stream readers must precede word parameters"
      readers := key :: readers
    | "word" => params := key :: params
    | _ => throw "expected array or word stream parameter"
  throw "more than 64 stream parameters"

def parseFunc (helpers : List Helper) : Parser Func := do
  let fn ← name
  expect "("
  expect "mut"
  expect "array"
  let target ← name
  let (readers,params) ← signature target
  let returnsWord ← accept "returns"
  if returnsWord then expect "word"
  let policy ← stepPolicy Loan.Elab.ceiling
  let width ← if let .publish _ := policy then do
    expect "width"
    pure (some (← Loan.Elab.ceiling))
  else pure none
  let sizes := readers.map fun r => "len(" ++ r ++ ")"
  let body ← block 16 { helpers, target, readers, names := params ++ sizes } returnsWord
  let work := Loan.Quote.exact (body.bound true).bound
  let output := Loan.Quote.exact (body.bound false).bound
  let work ← match policy with
    | .infer => pure work
    | .check b | .publish b => do
      if ok : work.bill.fits b = true then
        if let .publish _ := policy then pure (work.publish b ok) else pure work
      else throw s!"cannot prove '{fn}' pass step estimate {work.bill} ≤ {b}"
  let output ← match width with
    | none => pure output
    | some w => do
      if ok : output.bill.fits w = true then pure (output.publish w ok)
      else throw s!"cannot prove '{fn}' width estimate {output.bill} ≤ {w}"
  return ⟨fn,target,readers,params,returnsWord,body,work,output⟩

/-- Enter just after the declaration keyword. Leave all following tokens intact. -/
def parse (helpers : List Helper) (tokens : List String) : Except String (Func × List String) :=
  (parseFunc helpers).run tokens

end V.Stream
