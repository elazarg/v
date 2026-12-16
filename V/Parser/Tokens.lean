import Std

namespace V.Parser

inductive Lexeme where
  | word (text : String)
  | quoted (value : String)
  | number (value : Nat)
  | symbol (char : Char)
  | paired (first second : Char)
  | eof
  deriving BEq, Inhabited

structure Token where
  lexeme : Lexeme
  line : Nat
  deriving Inhabited

private def identifierStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def identifierContinue (c : Char) : Bool :=
  identifierStart c || c.isDigit

private def stringChar (c : Char) : Bool :=
  let code := c.toNat
  code ≥ 32 && !(code ≥ 127 && code ≤ 159) && code != 0x2028 && code != 0x2029 && c != '"'

partial def tokenize (chars : List Char) (line : Nat) (acc : List Token) :
    Except String (List Token) :=
  match chars with
  | [] => .ok ({ lexeme := .eof, line } :: acc).reverse
  | '/' :: '/' :: rest =>
    tokenize (rest.dropWhile (· != '\n')) line acc
  | '"' :: rest =>
    let (content, remaining) := rest.span stringChar
    match remaining with
    | '"' :: rest => tokenize rest line ({ lexeme := .quoted (String.ofList content), line } :: acc)
    | [] => .error s!"line {line}: unterminated string literal"
    | _ => .error s!"line {line}: control character in string literal"
  | c :: '=' :: rest =>
    if ['=', '!', '<', '>'].contains c then
      tokenize rest line ({ lexeme := .paired c '=', line } :: acc)
    else tokenizeSingle c ('=' :: rest) line acc
  | c :: rest => tokenizeSingle c rest line acc

where
  tokenizeSingle (c : Char) (rest : List Char) (line : Nat) (acc : List Token) :
      Except String (List Token) :=
    if c == '\n' then
      tokenize rest (line + 1) acc
    else if c.isWhitespace then
      tokenize rest line acc
    else if identifierStart c then
      let (suffix, remaining) := rest.span identifierContinue
      tokenize remaining line ({ lexeme := .word (String.ofList (c :: suffix)), line } :: acc)
    else if c.isDigit then
      let (suffix, remaining) := rest.span Char.isDigit
      let value := (c :: suffix).foldl (fun n digit => n * 10 + digit.toNat - '0'.toNat) 0
      tokenize remaining line ({ lexeme := .number value, line } :: acc)
    else if ['(', ')', '{', '}', '[', ']', ';', ',', '.', '+', '-', '*', '/', '%', '=', '<', '>'].contains c then
      tokenize rest line ({ lexeme := .symbol c, line } :: acc)
    else
      .error s!"line {line}: unexpected character '{c}'"

def Lexeme.describe : Lexeme → String
  | .word text => s!"'{text}'"
  | .quoted _ => "a string literal"
  | .number value => toString value
  | .symbol c => s!"'{c}'"
  | .paired first second => s!"'{first}{second}'"
  | .eof => "end of input"

def expected (description : String) (tokens : List Token) : Except String α :=
  match tokens with
  | token :: _ =>
    .error s!"line {token.line}: expected {description}, found {token.lexeme.describe}"
  | [] => .error s!"expected {description}, found end of input"

def expect (lexeme : Lexeme) (tokens : List Token) : Except String (List Token) :=
  match tokens with
  | token :: rest =>
    if token.lexeme == lexeme then .ok rest else expected lexeme.describe tokens
  | [] => expected lexeme.describe tokens

def parseName (tokens : List Token) (description := "a function name") :
    Except String (String × List Token) :=
  match tokens with
  | ⟨.word name, _⟩ :: rest => .ok (name, rest)
  | _ => expected description tokens

def parseNat (tokens : List Token) (description := "a natural number") :
    Except String (Nat × List Token) :=
  match tokens with
  | ⟨.number value, _⟩ :: rest => .ok (value, rest)
  | _ => expected description tokens

def parseCapacity (label : String) (tokens : List Token) :
    Except String (Nat × List Token) := do
  let rest ← expect (.word label) tokens
  parseNat rest s!"a natural number after '{label}'"

partial def parseChain [Inhabited α] (operator : Char → Option (α → α → α))
    (operand : List Token → Except String (α × List Token)) (acc : α)
    (tokens : List Token) : Except String (α × List Token) := do
  match tokens with
  | ⟨.symbol c, _⟩ :: rest =>
    if let some combine := operator c then
      let (rhs, remaining) ← operand rest
      parseChain operator operand (combine acc rhs) remaining
    else
      return (acc, tokens)
  | _ => return (acc, tokens)

partial def parseCommaTail [Inhabited α]
    (parseItem : List Token → Except String (α × List Token))
    (tokens : List Token) (reversed : List α) : Except String (List α × List Token) := do
  match tokens with
  | ⟨.symbol ',', _⟩ :: rest =>
    let (item, rest) ← parseItem rest
    parseCommaTail parseItem rest (item :: reversed)
  | _ => return (reversed.reverse, tokens)

def parseText (tokens : List Token) : Except String (String × List Token) :=
  match tokens with
  | ⟨.quoted value, _⟩ :: rest => .ok (value, rest)
  | _ => expected "a string literal" tokens

/-- All braced statement blocks consume the closing brace. The item parser
    consumes any statement terminator. Collect in reverse so both list and
    tree forms can finish with a tail-recursive pass. -/
partial def collectScopedBody (context : String) (scope : σ)
    (item : σ → List Token → Except String (α × σ × List Token)) (tokens : List Token)
    (reversed : List α) : Except String (List α × List Token) := do
  match tokens with
  | ⟨.symbol '}', _⟩ :: rest => return (reversed, rest)
  | ⟨.eof, _⟩ :: _ | [] => expected ("'}' to close the " ++ context) tokens
  | _ =>
    let (x, scope, rest) ← item scope tokens
    collectScopedBody context scope item rest (x :: reversed)

private def collectBody (context : String) (item : List Token → Except String (α × List Token))
    (tokens : List Token) (reversed : List α) : Except String (List α × List Token) :=
  collectScopedBody context () (fun _ ts => do
    let (x, rest) ← item ts
    return (x, (), rest)) tokens reversed

def parseBody (context : String) (item : List Token → Except String (α × List Token))
    (tokens : List Token) : Except String (List α × List Token) := do
  let (items, rest) ← collectBody context item tokens []
  return (items.reverse, rest)

/-- Only register and terminal blocks use a right-associated sequence tree.
    Preserve the final command without introducing a trailing skip. -/
def parseSequence (context : String) (item : List Token → Except String (α × List Token))
    (empty : α) (seq : α → α → α) (tokens : List Token) : Except String (α × List Token) := do
  let (items, rest) ← collectBody context item tokens []
  match items with
  | [] => return (empty, rest)
  | last :: earlier => return (earlier.foldl (fun tail x => seq x tail) last, rest)

end V.Parser
