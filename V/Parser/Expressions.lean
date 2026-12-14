import V.PoolSyntax
import V.Parser.Tokens

namespace V.Parser

def parseWordRef (tokens : List Token) : Except String (String × List Token) := do
  let (name, rest) ← parseName tokens "a word name"
  match rest with
  | ⟨.symbol '.', _⟩ :: rest =>
    let (member, rest) ← parseName rest "a state member name"
    return (name ++ "." ++ member, rest)
  | _ => return (name, rest)

private def additive : Char → Option (Expr → Expr → Expr)
  | '+' => some (.bin .add)
  | '-' => some (.bin .sub)
  | _ => none

private def multiplicative : Char → Option (Expr → Expr → Expr)
  | '*' => some (.bin .mul)
  | '/' => some (.bin .div)
  | '%' => some (.bin .mod)
  | _ => none

private def comparison : Lexeme → Option Cmp
  | .paired '=' '=' => some .eq
  | .paired '!' '=' => some .ne
  | .symbol '<' => some .lt
  | .paired '<' '=' => some .le
  | .symbol '>' => some .gt
  | .paired '>' '=' => some .ge
  | _ => none

def parseCmp (tokens : List Token) : Except String (Cmp × List Token) :=
  match tokens.head?.bind (fun token => comparison token.lexeme) with
  | some op => .ok (op, tokens.drop 1)
  | none => expected "'==', '!=', '<', '<=', '>', or '>='" tokens

mutual
  partial def parseExpr (tokens : List Token) (wordMode := false) :
      Except String (Expr × List Token) := do
    let (left, rest) ← parseSum wordMode tokens
    if wordMode then
      if let .ok (op, tail) := parseCmp rest then
        let (right, rest) ← parseSum wordMode tail
        return (.compare op left right, rest)
    return (left, rest)

  private partial def parseSum (wordMode : Bool) (tokens : List Token) :
      Except String (Expr × List Token) := do
    let (first, rest) ← parseFactor wordMode tokens
    parseChain additive (parseFactor wordMode) first rest

  private partial def parseFactor (wordMode : Bool) (tokens : List Token) :
      Except String (Expr × List Token) := do
    let (first, rest) ← parseValue wordMode tokens
    parseChain multiplicative (parseValue wordMode) first rest

  private partial def parseValue (wordMode : Bool) (tokens : List Token) :
      Except String (Expr × List Token) := do
    match wordMode, tokens with
    | true, ⟨.word "select", _⟩ :: ⟨.symbol '(', _⟩ :: rest =>
      let (condition, rest) ← parseExpr rest true
      let rest ← expect (.symbol ',') rest
      let (yes, rest) ← parseExpr rest true
      let rest ← expect (.symbol ',') rest
      let (no, rest) ← parseExpr rest true
      return (.select condition yes no, ← expect (.symbol ')') rest)
    | _, ⟨.number value, _⟩ :: rest => return (.lit value, rest)
    | _, ⟨.word name, _⟩ :: rest =>
      if wordMode then
        let (name, rest) ← parseWordRef tokens
        return (.var name, rest)
      else return (.var name, rest)
    | _, ⟨.symbol '(', _⟩ :: rest =>
      let (value, rest) ← parseExpr rest wordMode
      return (value, ← expect (.symbol ')') rest)
    | _, _ => expected "a natural number, variable name, or '('" tokens
end

def parseArrayExpr (tokens : List Token) : Except String (Expr × List Token) :=
  parseExpr tokens true

def parseArrayParam (tokens : List Token) : Except String (String × List Token) := do
  let rest ← expect (.word "word") tokens
  parseName rest "a word parameter name"

def parseWordOperand (reference : List Token → Except String (String × List Token))
    (tokens : List Token) : Except String (OwnArg × List Token) := do
  match tokens with
  | ⟨.number n, _⟩ :: rest => return (.lit n, rest)
  | _ =>
    let (name, rest) ← reference tokens
    return (.var name, rest)

partial def parseArrayLength (tokens : List Token) (owned : Bool := false) : Except String (String × List Token) := do
  let rest ← expect (.word "len") tokens
  let rest ← expect (.symbol '(') rest
  let (array, rest) ← parseName rest "an array parameter name"
  let mut array := array
  let mut rest := rest
  if owned then
    while let ⟨.symbol '.', _⟩ :: tail := rest do
      let (part, remaining) ← parseName tail "an owner component"
      array := array ++ "." ++ part
      rest := remaining
  return (array, ← expect (.symbol ')') rest)

private partial def parsePoolDivision (value : PoolExpr) (tokens : List Token) :
    Except String (PoolExpr × List Token) := do
  match tokens with
  | ⟨.symbol '/', _⟩ :: rest =>
    let (divisor, remaining) ← parseNat rest "a positive natural number divisor"
    if divisor == 0 then
      return ← expected "a positive natural number divisor" rest
    parsePoolDivision (.div value divisor) remaining
  | _ => return (value, tokens)

mutual
  partial def parsePoolExpr (tokens : List Token) (owned : Bool := false) :
      Except String (PoolExpr × List Token) := do
    let (value, rest) ← parsePoolAtom tokens owned
    parsePoolDivision value rest

  private partial def parsePoolAtom (tokens : List Token) (owned : Bool) :
      Except String (PoolExpr × List Token) := do
    match tokens with
    | ⟨.number value, _⟩ :: rest => return (.lit value, rest)
    | ⟨.word "len", _⟩ :: ⟨.symbol '(', _⟩ :: _ =>
      let (array, rest) ← parseArrayLength tokens owned
      return (.length array, rest)
    | ⟨.word "min", _⟩ :: ⟨.symbol '(', _⟩ :: rest =>
      let (left, rest) ← parsePoolExpr rest owned
      let rest ← expect (.symbol ',') rest
      let (right, rest) ← parsePoolExpr rest owned
      return (.min left right, ← expect (.symbol ')') rest)
    | ⟨.word name, _⟩ :: rest => return (.var name, rest)
    | ⟨.symbol '(', _⟩ :: rest =>
      let (value, rest) ← parsePoolExpr rest owned
      return (value, ← expect (.symbol ')') rest)
    | _ => expected (if owned then "a count expression" else "a pool word expression") tokens
end

end V.Parser
