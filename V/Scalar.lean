import V.ScalarExact
import V.ScalarParse

/-! Word helper declarations. Local declarations precede executable statements.
Recursion is excluded by resolving calls in the previously checked scope. -/
namespace V.Scalar

/-- Hide implementation-specific precision when publishing a helper's interface. -/
def Helper.publish (h : Helper) (n : Nat) (ok : h.upper ≤ n) : Helper :=
  { h with upper := n, bounded := fun xs => Nat.le_trans (h.bounded xs) ok }

def Helper.budget (h : Helper) (n : Nat) (ok : h.cost ≤ n) : Helper :=
  { h with cost := n, covered := Nat.le_trans h.covered ok }

namespace Parse
open WordCode

private def distinctName (taken : List String) : Parser String := do
  let key ← name
  if taken.contains key then throw s!"duplicate binding '{key}'"
  return key

private def parameters : Parser (List String) := do
  expect "("
  if ← accept ")" then return []
  let mut params := []
  for _ in [:64] do
    expect "word"
    params := (← distinctName params) :: params
    if ← accept ")" then return params.reverse
    expect ","
  throw "more than 64 parameters"

private def naturalLiteral : Parser Nat := do
  let t ← pop
  unless t.utf8ByteSize ≤ 20 && t.toList.all Char.isDigit do
    throw s!"expected a natural literal, found '{t}'"
  let some n := t.toNat? | throw "expected a natural literal"
  return n

private def locals (helpers : List Helper) (params : List String) :
    Parser (List String × Stmt) := do
  let mut xs := []
  let mut labels := params
  let mut init := Stmt.skip
  for _ in [:257] do
    if ← accept "let" then
      let dst ← distinctName labels
      expect "="
      let e ← expression helpers (xs ++ params)
      expect ";"
      init := .seq init (.write dst e)
      xs := dst :: xs
      labels := dst :: labels
    else if ← accept "state" then
      let label ← distinctName labels
      labels := label :: labels
      expect "{"
      for _ in [:257] do
        let dst := label ++ "." ++ (← name)
        if xs.contains dst then throw s!"duplicate field '{dst}'"
        expect "="
        let e ← expression helpers (xs ++ params)
        expect ";"
        init := .seq init (.write dst e)
        xs := dst :: xs
        if ← accept "}" then break
        if xs.length ≥ 256 then throw "more than 256 locals"
    else return (xs, init)
    if xs.length > 256 then throw "more than 256 locals"
  throw "more than 256 locals"

private def statements (helpers : List Helper) (params xs : List String) :
    Nat → Bool → Parser Stmt
  | 0, _ => throw "word helper blocks nested too deeply"
  | depth+1, inLoop => do
    let read := expression helpers (xs ++ params)
    let mut body := Stmt.skip
    for _ in [:1025] do
      match ← pop with
      | "}" => return body
      | "set" =>
        let dst ← path (← name)
        unless xs.contains dst do throw s!"'{dst}' is not a mutable local"
        expect "="
        body := .seq body (.write dst (← read))
        expect ";"
      | "return" =>
        if inLoop then throw "return must be outside repeat"
        body := .seq body (.ret (← read))
        expect ";"
      | "if" =>
        let c ← read
        expect "{"
        let yes ← statements helpers params xs depth inLoop
        let no ← if ← accept "else" then do
          expect "{"
          statements helpers params xs depth inLoop
        else pure Stmt.skip
        body := .seq body (.branch c yes no)
      | "repeat" =>
        let n ← naturalLiteral
        expect "{"
        body := .seq body (.rep n (← statements helpers params xs depth true))
      | "break" =>
        unless inLoop do throw "break outside repeat"
        body := .seq body (.mark .stop)
        expect ";"
      | "next" =>
        unless inLoop do throw "next outside repeat"
        body := .seq body (.mark .next)
        expect ";"
      | token => throw s!"expected a helper statement, found '{token}'"
    throw "more than 1024 statements in a helper block"

def helper (helpers : List Helper) : Parser Helper := do
  let fn ← distinctName (["min", "max", "len", "select"] ++ helpers.map Helper.name)
  let params ← parameters
  expect "returns"
  expect "word"
  let policy ← stepPolicy naturalLiteral
  let mut bound := none
  let mut claim := none
  for _ in [:2] do
    unless ← accept "ensures" do break
    expect "result"
    if ← accept "<=" then
      if bound.isSome then throw "duplicate result bound"
      let some n := word? (← pop) | throw "expected a 32-bit word bound"
      bound := some n.toNat
    else
      expect "=="
      if claim.isSome then throw "duplicate exact result"
      let e ← expression [] params
      let some t := e.promise params | throw "exact formula too large"
      claim := some t
  let upper := bound.getD largest
  expect "{"
  let (xs, init) ← locals helpers params
  let body ← statements helpers params xs 64 false
  let some a := (lower (.seq init body)).bind (·.finish none)
    | throw s!"'{fn}' must return a word on every path"
  let h ← match claim with
    | none => pure (a.helper fn params)
    | some t => match a.certify fn params t with
      | .ok checked => pure checked
      | .error msg => throw msg
  let h ← match policy with
    | .infer => pure h
    | .check limit | .publish limit => do
      if ok : h.cost ≤ limit then
        if let .publish _ := policy then pure (h.budget limit ok) else pure h
      else throw s!"'{fn}' needs {h.cost} steps, above {limit}"
  if ok : h.upper ≤ upper then return h.publish upper ok
  throw s!"'{fn}' result bound {h.upper} exceeds {upper}"

end Parse

/-- Parse a pure word function with the leading `fn` already consumed. -/
def parseHelper (helpers : List Helper) (tokens : List String) : Except String (Helper × List String) :=
  (Parse.helper helpers).run tokens

end V.Scalar
