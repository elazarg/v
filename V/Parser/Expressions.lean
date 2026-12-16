import V.OwnerLabels
import V.Parser.Tokens

namespace V.Parser

/-- Index identifier tokens in a single body, including nested blocks.
    Stop at its own closing brace so later declarations cannot interfere. -/
def bodyNames (tokens : List Token) : List (String × Nat) := Id.run do
  let mut depth := 0
  let mut names := []
  for token in tokens do
    match token.lexeme with
    | .symbol '{' => depth := depth + 1
    | .symbol '}' => if depth == 0 then break else depth := depth - 1
    | .word name => names := (name, token.line) :: names
    | _ => pure ()
  return names.reverse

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

inductive ExprMode where
  | plain | array | owned (labels : Option OwnShape) | pool
  deriving BEq, Inhabited

mutual
  partial def parseExpr (tokens : List Token) (mode : ExprMode := .plain) :
      Except String (Expr × List Token) := do
    let (left, rest) ← parseSum mode tokens
    if mode != .plain then
      if let .ok (op, tail) := parseCmp rest then
        let (right, rest) ← parseSum mode tail
        -- Immediate equality guards have one canonical orientation.
        match op, left, right with
        | _, _, .lit _ => pure ()
        | .eq, .lit _, _ | .ne, .lit _, _ => return (.compare op right left, rest)
        | _, _, _ => pure ()
        return (.compare op left right, rest)
    return (left, rest)

  private partial def parseSum (mode : ExprMode) (tokens : List Token) :
      Except String (Expr × List Token) := do
    let (first, rest) ← parseFactor mode tokens
    parseChain additive (parseFactor mode) first rest

  private partial def parseFactor (mode : ExprMode) (tokens : List Token) :
      Except String (Expr × List Token) := do
    let (first, rest) ← parseValue mode tokens
    parseChain multiplicative (parseValue mode) first rest

  private partial def parseValue (mode : ExprMode) (tokens : List Token) :
      Except String (Expr × List Token) := do
    match mode, tokens with
    | .array, ⟨.word "len", _⟩ :: ⟨.symbol '(', _⟩ :: _ =>
      throw "array word expressions cannot read len(...), pass a checked word count or count during traversal"
    | .pool, ⟨.word "len", _⟩ :: ⟨.symbol '(', _⟩ :: _ =>
      let (name, rest) ← parseArrayLength tokens
      return (.length name, rest)
    | .owned labels, ⟨.word "len", _⟩ :: ⟨.symbol '(', _⟩ :: _ =>
      let (name, rest) ← parseArrayLength tokens true
      let path := (labels.bind (·.route name)).map OwnShape.fieldPath
      return (.length (path.getD name), rest)
    | .array, ⟨.word "min", _⟩ :: ⟨.symbol '(', _⟩ :: rest
    | .pool, ⟨.word "min", _⟩ :: ⟨.symbol '(', _⟩ :: rest
    | .owned _, ⟨.word "min", _⟩ :: ⟨.symbol '(', _⟩ :: rest =>
      let (x, rest) ← parseExpr rest mode
      let rest ← expect (.symbol ',') rest
      let (y, rest) ← parseExpr rest mode
      return (.min x y, ← expect (.symbol ')') rest)
    | .array, ⟨.word "select", _⟩ :: ⟨.symbol '(', _⟩ :: rest
    | .pool, ⟨.word "select", _⟩ :: ⟨.symbol '(', _⟩ :: rest
    | .owned _, ⟨.word "select", _⟩ :: ⟨.symbol '(', _⟩ :: rest =>
      let (condition, rest) ← parseExpr rest mode
      let rest ← expect (.symbol ',') rest
      let (yes, rest) ← parseExpr rest mode
      let rest ← expect (.symbol ',') rest
      let (no, rest) ← parseExpr rest mode
      return (.select condition yes no, ← expect (.symbol ')') rest)
    | .array, ⟨.word name, _⟩ :: ⟨.symbol '(', _⟩ :: rest
    | .owned _, ⟨.word name, _⟩ :: ⟨.symbol '(', _⟩ :: rest
    | .pool, ⟨.word name, _⟩ :: ⟨.symbol '(', _⟩ :: rest =>
      if let ⟨.symbol ')', _⟩ :: after := rest then return (.invoke name [] none, after)
      let (arg, rest) ← parseExpr rest mode
      let (args, rest) ← parseCommaTail (parseExpr · mode) rest [arg]
      return (.invoke name args none, ← expect (.symbol ')') rest)
    | _, ⟨.number value, _⟩ :: rest => return (.lit value, rest)
    | _, ⟨.word name, _⟩ :: rest =>
      if mode == .array then
        let (name, rest) ← parseWordRef tokens
        return (.var name, rest)
      else return (.var name, rest)
    | _, ⟨.symbol '(', _⟩ :: rest =>
      let (value, rest) ← parseExpr rest mode
      return (value, ← expect (.symbol ')') rest)
    | _, _ => expected "a natural number, variable name, or '('" tokens
end

/-- A bare handle named `word` is still an owner or reader. The marker
    starts a scalar argument only when followed by an expression. -/
def startsWordArg : List Token → Bool
  | ⟨.symbol ',', _⟩ :: ⟨.word "word", _⟩ :: ⟨.word _, _⟩ :: _
  | ⟨.symbol ',', _⟩ :: ⟨.word "word", _⟩ :: ⟨.number _, _⟩ :: _
  | ⟨.symbol ',', _⟩ :: ⟨.word "word", _⟩ :: ⟨.symbol '(', _⟩ :: _ => true
  | _ => false

def parseArrayExpr (tokens : List Token) : Except String (Expr × List Token) :=
  parseExpr tokens .array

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

end V.Parser
