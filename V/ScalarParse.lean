import V.ScalarExpr

/-! Shared tokens and a precedence parser for word expressions. -/
namespace V.Scalar

private def nameChar (c : Char) := c.isAlphanum || c == '_'

def isName (s : String) : Bool :=
  s.toList.head?.any (fun c => c.isAlpha || c == '_') && s.toList.all nameChar

def word? (s : String) : Option Word := do
  guard (s.utf8ByteSize ≤ 10)
  let n ← match s.toList with
    | '0' :: 'x' :: digits | '0' :: 'X' :: digits => do
      guard (!digits.isEmpty && digits.all Char.isHexDigit)
      pure (digits.foldl (fun n c =>
        n*16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0)
    | _ => do
      guard (s.toList.all Char.isDigit)
      s.toNat?
  guard (n < 2^32)
  return BitVec.ofNat 32 n

private def two (s : String) : Bool :=
  ["==", "!=", "<=", ">=", "<<", ">>", "&&", "||", "->", "=>", ".."].contains s

private def tokens : Nat → List Char → List String → Except String (List String)
  | _, [], out => .ok out.reverse
  | 0, _, _ => .error "input too long"
  | n+1, '/' :: '/' :: rest, out =>
    tokens n (rest.dropWhile fun c => c != '\n' && c != '\r') out
  | n+1, '"' :: rest, out =>
    let (path, tail) := rest.span fun c => c != '"' && c != '\n' && c != '\r'
    match tail with
    | '"' :: more => tokens n more (("\"" ++ String.ofList path ++ "\"") :: out)
    | _ => .error "unterminated string"
  | n+1, c :: rest, out =>
    if c.isWhitespace then tokens n rest out
    else if nameChar c then
      let (part, tail) := rest.span nameChar
      tokens n tail (String.ofList (c :: part) :: out)
    else
      match rest with
      | d :: tail =>
        let op := String.ofList [c,d]
        if two op then tokens n tail (op :: out) else tokens n rest (String.singleton c :: out)
      | [] => .ok (String.singleton c :: out).reverse

def lex (src : String) : Except String (List String) :=
  tokens src.utf8ByteSize src.toList []

namespace Parse

/-- Preserve the cursor on failure. A source loader can recover the line
of the last consumed token while standalone callers get plain diagnostics. -/
abbrev Parser := EStateM String (List String)

instance : MonadLift (Except String) Parser where
  monadLift x := match x with
    | .ok a => pure a
    | .error e => throw e

def Parser.run (p : Parser α) (ts : List String)
    (locate : List String → String → String := fun _ msg => msg) :
    Except String (α × List String) :=
  match EStateM.run p ts with
  | .ok a s => .ok (a,s)
  | .error e s => .error (locate s e)

def pop : Parser String := do
  let t :: rest ← get | throw "unexpected end of input"
  set rest
  return t

def accept (token : String) : Parser Bool := do
  if let t :: rest ← get then
    if t == token then
      set rest
      return true
  return false

def expect (token : String) : Parser Unit := do
  let found ← pop
  unless found == token do throw s!"expected '{token}', found '{found}'"

def amount : Parser Nat := do
  let token ← pop
  if token.length > 20 then throw "amount exceeds 20 digits"
  let some n := token.toNat? | throw s!"expected a nonnegative amount, found '{token}'"
  return n

/-- A local ceiling checks the inferred price. A public budget also
selects the price available to callers and replacement checks. -/
inductive StepPolicy (α : Type) where
  | infer
  | check (limit : α)
  | publish (limit : α)

def stepPolicy (price : Parser α) (optional : Bool := false) : Parser (StepPolicy α) := do
  if ← accept "budget" then
    expect "steps"
    return .publish (← price)
  if optional && (← get).head? != some "steps" then return .infer
  expect "steps"
  if ← accept "infer" then return .infer
  expect "at_most"
  return .check (← price)

def name : Parser String := do
  let n ← pop
  unless isName n do throw s!"expected a name, found '{n}'"
  return n

def path (head : String) : Parser String := do
  let mut n := head
  for _ in [:32] do
    unless ← accept "." do return n
    n := n ++ "." ++ (← name)
  throw "too many components in a name"

private def binary : String → Option (Bin × Nat)
  | "*" => some (.mul, 8)
  | "/" => some (.div, 8)
  | "%" => some (.mod, 8)
  | "+" => some (.add, 7)
  | "-" => some (.sub, 7)
  | "<<" => some (.shl, 6)
  | ">>" => some (.shr, 6)
  | "&" => some (.band, 5)
  | "^" => some (.bxor, 4)
  | "|" => some (.bor, 3)
  | "==" => some (.eq, 2)
  | "!=" => some (.ne, 2)
  | "<" => some (.lt, 2)
  | "<=" => some (.le, 2)
  | ">" => some (.gt, 2)
  | ">=" => some (.ge, 2)
  | _ => none

private def resolve (helpers : List Helper) (fn : String) (xs : List Expr) : Parser Expr := do
  match fn, xs with
  | "select", [c,x,y] => return .select c x y
  | "min", [x,y] => return .bin .min x y
  | "max", [x,y] => return .bin .max x y
  | "select", _ | "min", _ | "max", _ => throw s!"wrong number of arguments for '{fn}'"
  | _, _ =>
    let some h := helpers.find? (·.name == fn) | throw s!"unknown word function '{fn}'"
    unless h.params.length == xs.length do throw s!"'{fn}' expects {h.params.length} arguments"
    return .call h (.ofList xs)

private def atom (helpers : List Helper) (names : List String) (read : Nat → Parser Expr) :
    Parser Expr := do
  let t ← pop
  match t with
  | "(" =>
    let e ← read 0
    expect ")"
    return e
  | "-" => return .unary .neg (← read 9)
  | "!" => return .unary .not (← read 9)
  | "~" => return .unary .bnot (← read 9)
  | _ =>
    if let some w := word? t then return .lit w
    unless isName t do throw s!"expected word expression or unsigned 32-bit literal, found '{t}'"
    let mut key ← path t
    if ← accept "(" then
      if key == "len" then
        key := "len(" ++ (← path (← name)) ++ ")"
        expect ")"
      else
        if ← accept ")" then return ← resolve helpers key []
        let mut xs := []
        for _ in [:64] do
          xs := (← read 0) :: xs
          if ← accept ")" then return ← resolve helpers key xs.reverse
          expect ","
        throw "more than 64 word arguments"
    unless names.contains key do throw s!"unknown word '{key}'"
    return .var key

private def expr (helpers : List Helper) (names : List String) : Nat → Nat → Parser Expr
  | 0, _ => throw "word expression nested too deeply"
  | n+1, prec => do
    let mut e ← atom helpers names (expr helpers names n)
    let mut compared := false
    for _ in [:257] do
      let t :: rest ← get | return e
      let some (op, p) := binary t | return e
      if p < prec then return e
      if p == 2 then
        if compared then throw "parenthesize nested comparisons"
        compared := true
      set rest
      let rhs ← expr helpers names n (p+1)
      e := .bin op e rhs
    throw "more than 256 binary operators in a word expression"

def expression (helpers : List Helper) (names : List String) : Parser Expr :=
  expr helpers names 64 0

end Parse

def parseExpr (helpers : List Helper) (names tokens : List String) :
    Except String (Expr × List String) :=
  (Parse.expression helpers names).run tokens

end V.Scalar
