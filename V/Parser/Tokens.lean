import V.Decimal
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

/-- Limit recursive descent independently of the number of statements. -/
def nestingLimit := 1024

private def hexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')

private def digitValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

-- Scan directly over the input. A rejected prefix need not allocate the
-- remaining characters or build a token for each unmatched parenthesis.
partial def tokenize (src : String.Slice) (line : Nat) (acc : List Token)
    (depth : Nat := 0) : Except String (List Token) := do
  let some c := src.front? | return ({ lexeme := .eof, line } :: acc).reverse
  let rest := src.drop 1
  if c == '\r' || c == '\n' then
    let rest := if c == '\r' && rest.front? == some '\n' then rest.drop 1 else rest
    tokenize rest (line + 1) acc depth
  else if c.isWhitespace then
    tokenize rest line acc depth
  else if c == '/' && rest.front? == some '/' then
    tokenize (rest.dropWhile (fun x : Char => x != '\n' && x != '\r')) line acc depth
  else if c == '"' then
    let content := rest.takeWhile stringChar
    let tail := rest.dropWhile stringChar
    match tail.front? with
    | some '"' => tokenize (tail.drop 1) line (⟨.quoted content.toString, line⟩ :: acc) depth
    | none => throw s!"line {line}: unterminated string literal"
    | _ => throw s!"line {line}: control character in string literal"
  else if ['=', '!', '<', '>'].contains c && rest.front? == some '=' then
    tokenize (rest.drop 1) line (⟨.paired c '=', line⟩ :: acc) depth
  else if identifierStart c then
    let name := src.takeWhile identifierContinue
    tokenize (src.dropWhile identifierContinue) line (⟨.word name.toString, line⟩ :: acc) depth
  else if c.isDigit then
    let hex := c == '0' && rest.front? == some 'x'
    let start := if hex then rest.drop 1 else src
    let digit := if hex then hexDigit else Char.isDigit
    let digits := start.takeWhile digit
    if digits.isEmpty then throw s!"line {line}: expected hexadecimal digits after '0x'"
    if digits.utf8ByteSize > decimalLimit then
      throw s!"line {line}: numeric literal exceeds {decimalLimit} digits"
    let tail := start.dropWhile digit
    if tail.front?.any identifierStart then
      throw s!"line {line}: expected a separator after the number"
    let base := if hex then 16 else 10
    let value := digits.foldl (fun n d => n * base + digitValue d) 0
    tokenize tail line (⟨.number value, line⟩ :: acc) depth
  else if ['(', ')', '{', '}', '[', ']', ';', ',', '.', '+', '-', '*', '/', '%', '=', '<', '>'].contains c then
    let next := if ['(', '{', '['].contains c then depth + 1
      else if [')', '}', ']'].contains c then depth - 1 else depth
    if next > nestingLimit then throw s!"line {line}: nesting exceeds {nestingLimit} levels"
    tokenize rest line (⟨.symbol c, line⟩ :: acc) next
  else
    throw s!"line {line}: unexpected character '{c}'"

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
    (tokens : List Token) (count : Nat := 0) : Except String (α × List Token) := do
  match tokens with
  | ⟨.symbol c, line⟩ :: rest =>
    if let some combine := operator c then
      if count ≥ nestingLimit then throw s!"line {line}: expression exceeds {nestingLimit} operators"
      let (rhs, remaining) ← operand rest
      parseChain operator operand (combine acc rhs) remaining (count + 1)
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
