import V.TerminalSyntax

namespace V

private inductive Lexeme where
  | word (text : String)
  | quoted (value : String)
  | number (value : Nat)
  | symbol (char : Char)
  | paired (first second : Char)
  | eof
  deriving BEq, Inhabited

private structure Token where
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

private partial def tokenize (chars : List Char) (line : Nat) (acc : List Token) :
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

private def Lexeme.describe : Lexeme → String
  | .word text => s!"'{text}'"
  | .quoted _ => "a string literal"
  | .number value => toString value
  | .symbol c => s!"'{c}'"
  | .paired first second => s!"'{first}{second}'"
  | .eof => "end of input"

private def expected (description : String) (tokens : List Token) : Except String α :=
  match tokens with
  | token :: _ =>
    .error s!"line {token.line}: expected {description}, found {token.lexeme.describe}"
  | [] => .error s!"expected {description}, found end of input"

private def expect (lexeme : Lexeme) (tokens : List Token) : Except String (List Token) :=
  match tokens with
  | token :: rest =>
    if token.lexeme == lexeme then .ok rest else expected lexeme.describe tokens
  | [] => expected lexeme.describe tokens

private def parseName (tokens : List Token) (description := "a function name") :
    Except String (String × List Token) :=
  match tokens with
  | ⟨.word name, _⟩ :: rest => .ok (name, rest)
  | _ => expected description tokens

private def parseNat (tokens : List Token) (description := "a natural number") :
    Except String (Nat × List Token) :=
  match tokens with
  | ⟨.number value, _⟩ :: rest => .ok (value, rest)
  | _ => expected description tokens

private def parseCapacity (label : String) (tokens : List Token) :
    Except String (Nat × List Token) := do
  let rest ← expect (.word label) tokens
  parseNat rest s!"a natural number after '{label}'"

private def parseWordRef (tokens : List Token) : Except String (String × List Token) := do
  let (name, rest) ← parseName tokens "a word name"
  match rest with
  | ⟨.symbol '.', _⟩ :: rest =>
    let (member, rest) ← parseName rest "a state member name"
    return (name ++ "." ++ member, rest)
  | _ => return (name, rest)

private partial def parseChain [Inhabited α] (operator : Char → Option (α → α → α))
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

mutual
  private partial def parseCost (tokens : List Token) : Except String (Cost × List Token) := do
    let (first, rest) ← parseProduct tokens
    parseChain (fun c => if c == '+' then some .add else none) parseProduct first rest

  private partial def parseProduct (tokens : List Token) : Except String (Cost × List Token) := do
    let (first, rest) ← parseAtom tokens
    parseChain (fun c => if c == '*' then some .mul else none) parseAtom first rest

  private partial def parseAtom (tokens : List Token) : Except String (Cost × List Token) := do
    match tokens with
    | ⟨.number value, _⟩ :: rest => return (.lit value, rest)
    | ⟨.word "n", _⟩ :: rest => return (.param, rest)
    | ⟨.word "bits", _⟩ :: rest =>
      let rest ← expect (.symbol '(') rest
      let rest ← expect (.word "n") rest
      match rest with
      | ⟨.symbol '+', _⟩ :: rest =>
        let (offset, rest) ← parseNat rest "a natural number offset for bits"
        return (.bits offset, ← expect (.symbol ')') rest)
      | _ => return (.bits 0, ← expect (.symbol ')') rest)
    | ⟨.symbol '(', _⟩ :: rest =>
      let (cost, remaining) ← parseCost rest
      return (cost, ← expect (.symbol ')') remaining)
    | _ => expected "a natural number, 'n', 'bits(n)', or '('" tokens
end

private def parseCostCases (tokens : List Token) : Except String ((Cost × Cost) × List Token) := do
  let rest ← expect (.symbol '(') tokens
  let (zero, rest) ← parseCost rest
  let rest ← expect (.symbol ',') rest
  let (positive, rest) ← parseCost rest
  return ((zero, positive), ← expect (.symbol ')') rest)

private def parseContractCost (single : Cost → Contract) (cases : Cost → Cost → Contract)
    (tokens : List Token) : Except String (Contract × List Token) := do
  match tokens with
  | ⟨.word "ifzero", _⟩ :: rest =>
    let ((zero, positive), rest) ← parseCostCases rest
    return (cases zero positive, rest)
  | _ =>
    let (cost, rest) ← parseCost tokens
    return (single cost, rest)

private def parseContract (tokens : List Token) : Except String (Contract × List Token) := do
  match tokens with
  | ⟨.word "infer", _⟩ :: rest => return (.infer, rest)
  | ⟨.word "exact", _⟩ :: rest => parseContractCost .exact .exactCases rest
  | ⟨.word "at_most", _⟩ :: rest => parseContractCost .atMost .atMostCases rest
  | _ => expected "'infer', 'exact', or 'at_most'" tokens

private def parseFrames (tokens : List Token) : Except String (Option Nat × List Token) :=
  match tokens with
  | ⟨.word "frames", _⟩ :: ⟨.number frames, _⟩ :: rest => .ok (some frames, rest)
  | ⟨.word "frames", _⟩ :: rest => expected "a natural number after 'frames'" rest
  | _ => .ok (none, tokens)

private def parseSpent (tokens : List Token) : Except String (Option (Cost × Cost) × List Token) := do
  match tokens with
  | ⟨.word "spent", _⟩ :: rest =>
    let rest ← expect (.word "ifzero") rest
    let (costs, rest) ← parseCostCases rest
    return (some costs, rest)
  | _ => return (none, tokens)

private def sequence (reversed : List Cmd) : Cmd :=
  match reversed with
  | [] => .skip
  | last :: earlier => earlier.foldl (fun tail cmd => .seq cmd tail) last

mutual
  private partial def parseBlock (tokens : List Token) (reversed : List Cmd) :
      Except String (Cmd × List Token) := do
    match tokens with
    | ⟨.symbol '}', _⟩ :: rest => return (sequence reversed, rest)
    | ⟨.eof, _⟩ :: _ | [] => expected "'}' to close the block" tokens
    | _ =>
      let (cmd, rest) ← parseCommand tokens
      parseBlock rest (cmd :: reversed)

  private partial def parseCommand (tokens : List Token) : Except String (Cmd × List Token) := do
    match tokens with
    | ⟨.word "inc", _⟩ :: rest => return (.inc, ← expect (.symbol ';') rest)
    | ⟨.word "dec", _⟩ :: rest => return (.dec, ← expect (.symbol ';') rest)
    | ⟨.word "call", _⟩ :: rest =>
      let (name, remaining) ← parseName rest
      return (.call name, ← expect (.symbol ';') remaining)
    | ⟨.word "repeat", _⟩ :: rest =>
      let remaining ← expect (.word "n") rest
      let remaining ← expect (.symbol '{') remaining
      let (body, remaining) ← parseBlock remaining []
      return (.repeatN body, remaining)
    | ⟨.word "ifzero", _⟩ :: rest =>
      let rest ← expect (.symbol '{') rest
      let (zero, rest) ← parseBlock rest []
      let rest ← expect (.word "else") rest
      let rest ← expect (.symbol '{') rest
      let (positive, rest) ← parseBlock rest []
      return (.ifZero zero positive, rest)
    | _ => expected "'inc', 'dec', 'call', 'repeat', 'ifzero', or '}'" tokens
end

private def parseDecl (tokens : List Token) : Except String (Decl × List Token) := do
  let rest ← expect (.word "fn") tokens
  let (name, rest) ← parseName rest
  let rest ← expect (.symbol '(') rest
  let rest ← expect (.word "n") rest
  let rest ← expect (.symbol ')') rest
  let rest ← expect (.word "steps") rest
  let (contract, rest) ← parseContract rest
  let (frames, rest) ← parseFrames rest
  let (spent, rest) ← parseSpent rest
  let rest ← expect (.symbol '{') rest
  let (body, rest) ← parseBlock rest []
  return ({ name, contract, body, frames, spent }, rest)

private partial def parseCommaTail [Inhabited α]
    (parseItem : List Token → Except String (α × List Token))
    (tokens : List Token) (reversed : List α) : Except String (List α × List Token) := do
  match tokens with
  | ⟨.symbol ',', _⟩ :: rest =>
    let (item, rest) ← parseItem rest
    parseCommaTail parseItem rest (item :: reversed)
  | _ => return (reversed.reverse, tokens)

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

private def parseCmp (tokens : List Token) : Except String (Cmp × List Token) :=
  match tokens.head?.bind (fun token => comparison token.lexeme) with
  | some op => .ok (op, tokens.drop 1)
  | none => expected "'==', '!=', '<', '<=', '>', or '>='" tokens

mutual
  private partial def parseExpr (tokens : List Token) (wordMode := false) :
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

private def parseArrayExpr (tokens : List Token) : Except String (Expr × List Token) :=
  parseExpr tokens true

private def parseText (tokens : List Token) : Except String (String × List Token) :=
  match tokens with
  | ⟨.quoted value, _⟩ :: rest => .ok (value, rest)
  | _ => expected "a string literal" tokens

private def parseArrayParam (tokens : List Token) : Except String (String × List Token) := do
  let rest ← expect (.word "word") tokens
  parseName rest "a word parameter name"

private def parseWordOperand (reference : List Token → Except String (String × List Token))
    (tokens : List Token) : Except String (OwnArg × List Token) := do
  match tokens with
  | ⟨.number n, _⟩ :: rest => return (.lit n, rest)
  | _ =>
    let (name, rest) ← reference tokens
    return (.var name, rest)

private def parseOwnArg := parseWordOperand (parseName · "a natural number or word parameter name")

/-- Only type positions recognize a loan's payload. Bare loan retains
    its original meaning for libraries with one shared reader. -/
private def parseOwnTypeName (tokens : List Token) (description : String) :
    Except String (String × List Token) := do
  match tokens with
  | ⟨.word "loan", _⟩ :: ⟨.symbol '(', _⟩ :: rest =>
    let rest ← expect (.word "array") rest
    match rest with
    | ⟨.symbol ',', _⟩ :: rest =>
      let rest ← expect (.word "array") rest
      return ("loan", ← expect (.symbol ')') rest)
    | _ => return ("loan(array)", ← expect (.symbol ')') rest)
  | _ => parseName tokens description

private partial def parseOwnShape (tokens : List Token) (description : String)
    (leaf : List Token → String → Except String (String × List Token) := fun ts desc => parseName ts desc) :
    Except String (OwnShape × List Token) := do
  match tokens with
  | ⟨.symbol '(', _⟩ :: rest =>
    let (left, rest) ← parseOwnShape rest description leaf
    let (right, rest) ← parseOwnShape (← expect (.symbol ',') rest) description leaf
    return (.pair left right, ← expect (.symbol ')') rest)
  | _ =>
    let (name, rest) ← leaf tokens description
    return (.name name, rest)

private def parseOwnInput (tokens : List Token) (description : String)
    (leaf : List Token → String → Except String (String × List Token) := fun ts desc => parseName ts desc) :
    Except String (OwnShape × List Token) := do
  let (input, rest) ← parseOwnShape tokens description leaf
  match rest with
  -- A bare `word` may be an owner name. Leave `word name` for argument parsing.
  | ⟨.symbol ',', _⟩ :: ⟨.word "word", _⟩ :: ⟨.word _, _⟩ :: _ => return (input, rest)
  | ⟨.symbol ',', _⟩ :: (tail@(⟨.word _, _⟩ :: _))
  | ⟨.symbol ',', _⟩ :: (tail@(⟨.symbol '(', _⟩ :: _)) =>
    let (right, rest) ← parseOwnShape tail description leaf
    return (.pair input right, rest)
  | _ => return (input, rest)

private partial def parseArrayLength (tokens : List Token) (owned : Bool := false) : Except String (String × List Token) := do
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
  private partial def parsePoolExpr (tokens : List Token) (owned : Bool := false) :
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

/-- Stop before the helper name. A helper named first or second is still
    valid when it is followed by the argument list instead of a dot. -/
private def borrowPath : List Token → List Bool × List Token
  | ⟨.word "first", _⟩ :: ⟨.symbol '.', _⟩ :: rest =>
    let (path, tail) := borrowPath rest
    (false :: path, tail)
  | ⟨.word "second", _⟩ :: ⟨.symbol '.', _⟩ :: rest =>
    let (path, tail) := borrowPath rest
    (true :: path, tail)
  | tokens => ([], tokens)

mutual
  private partial def parseOwnBody (tokens : List Token) (reversed : List OwnStmt) :
      Except String (List OwnStmt × List Token) := do
    match tokens with
    | ⟨.symbol '}', _⟩ :: rest => return (reversed.reverse, rest)
    | _ =>
      let (stmt, rest) ← parseOwnStmt tokens
      parseOwnBody rest (stmt :: reversed)

  private partial def parseOwnArms (tokens : List Token)
      (reversed : List (String × List OwnStmt)) :
      Except String (List (String × List OwnStmt) × List Token) := do
    match tokens with
    | ⟨.symbol '}', _⟩ :: rest => return (reversed.reverse, rest)
    | _ =>
      let (tag, rest) ← parseName tokens "a match arm tag"
      let rest ← expect (.symbol '{') rest
      let (body, rest) ← parseOwnBody rest []
      parseOwnArms rest ((tag, body) :: reversed)

  private partial def parseOwnStmt (tokens : List Token) :
      Except String (OwnStmt × List Token) := do
    let unary (ctor : OwnArg → OwnStmt) (rest : List Token) := do
      let (arg, rest) ← parseOwnArg rest
      return (ctor arg, ← expect (.symbol ';') rest)
    let focus (right : Bool) (rest : List Token) := do
      let (body, rest) ← parseOwnBody (← expect (.symbol '{') rest) []
      return (OwnStmt.focus right body, rest)
    let alternatives (ctor : List OwnStmt → List OwnStmt → OwnStmt) (rest : List Token) := do
      let (yes, rest) ← parseOwnBody (← expect (.symbol '{') rest) []
      let rest ← expect (.word "else") rest
      let (no, rest) ← parseOwnBody (← expect (.symbol '{') rest) []
      return (ctor yes no, rest)
    let invocation (description : String) (rest : List Token) := do
      let (fn, rest) ← parseName rest description
      let rest ← expect (.symbol '(') rest
      let (args, rest) ← match rest with
        | ⟨.symbol ')', _⟩ :: _ => pure ([], rest)
        | _ => do
          let (arg, rest) ← parseOwnArg rest
          parseCommaTail parseOwnArg rest [arg]
      return (fn, args, ← expect (.symbol ')') rest)
    match tokens with
    | ⟨.word "word", _⟩ :: rest =>
      let (name, rest) ← parseName rest "a local word name"
      let (expr, rest) ← parsePoolExpr (← expect (.symbol '=') rest) true
      return (.word name expr, ← expect (.symbol ';') rest)
    | ⟨.word "if", _⟩ :: rest =>
      let (arg, rest) ← parseOwnArg rest
      let rest ← expect (.paired '=' '=') rest
      alternatives (.ifZero arg) (← expect (.number 0) rest)
    | ⟨.word "save", _⟩ :: rest => unary .save rest
    | ⟨.word "take", _⟩ :: rest =>
      let (name, rest) ← parseName rest "a local word name"
      return (.take name, ← expect (.symbol ';') rest)
    | ⟨.word "scratch", _⟩ :: rest => alternatives .scratch rest
    | ⟨.word "commit", _⟩ :: rest =>
      let (arg, rest) ← parseOwnArg (← expect (.symbol '(') rest)
      let (args, rest) ← parseCommaTail parseOwnArg rest [arg]
      let rest ← expect (.symbol ')') rest
      return (.commit args, ← expect (.symbol ';') rest)
    | ⟨.word "start", _⟩ :: rest => return (.start, ← expect (.symbol ';') rest)
    | ⟨.word "advance", _⟩ :: rest =>
      let (item, rest) ← parseName rest "an item name"
      let rest ← expect (.symbol '=') rest
      let (edit, rest) ← parseArrayExpr rest
      return (.advance item edit, ← expect (.symbol ';') rest)
    | ⟨.word "reserve", _⟩ :: rest => unary .reserve rest
    | ⟨.word "trim", _⟩ :: rest => unary .trim rest
    | ⟨.word "fill", _⟩ :: rest => unary .fill rest
    | ⟨.word "cancel", _⟩ :: rest => return (.cancel, ← expect (.symbol ';') rest)
    | ⟨.word "wrap", _⟩ :: rest =>
      let (typeName, rest) ← parseOwnTypeName rest "a linear type name"
      let rest ← expect (.symbol '.') rest
      let (tag, rest) ← parseName rest "a linear type case tag"
      return (.wrap typeName tag, ← expect (.symbol ';') rest)
    | ⟨.word "match", _⟩ :: rest =>
      let (side, rest) := match rest with
        | ⟨.word "first", _⟩ :: rest => (some false, rest)
        | ⟨.word "second", _⟩ :: rest => (some true, rest)
        | _ => (none, rest)
      let (arms, rest) ← parseOwnArms (← expect (.symbol '{') rest) []
      return (.cases side arms, rest)
    | ⟨.word "reorder", _⟩ :: rest =>
      let (source, rest) ← parseOwnShape rest "an input owner label"
      let (target, rest) ← parseOwnShape (← expect (.word "to") rest) "an output owner label"
      return (.reorder source target, ← expect (.symbol ';') rest)
    | ⟨.word "first", _⟩ :: rest => focus false rest
    | ⟨.word "second", _⟩ :: rest => focus true rest
    | ⟨.word "call", _⟩ :: rest =>
      let (mode, rest) := match rest with
        | ⟨.word "contract", _⟩ :: (tail@(⟨.word _, _⟩ :: _)) => (CallMode.contract, tail)
        | _ => (CallMode.linked, rest)
      let (fn, args, rest) ← invocation "an owned function name" rest
      return (.call mode fn args, ← expect (.symbol ';') rest)
    | ⟨.word "borrow", _⟩ :: rest =>
      let (path, rest) := borrowPath rest
      let (fn, args, rest) ← invocation "an array function name" rest
      match rest with
      | ⟨.word "into", _⟩ :: rest =>
        let (dest, rest) ← parseName rest "a local word name"
        return (.borrowInto path fn args dest, ← expect (.symbol ';') rest)
      | _ =>
        let stmt := path.foldr (fun side body => OwnStmt.focus side [body]) (.borrow fn args)
        return (stmt, ← expect (.symbol ';') rest)
    | _ => expected "an owned function statement or '}'" tokens
end

private def parseMeasurePathTail (tokens : List Token) (reversed : List Bool) :
    Except String (List Bool × List Token) :=
  match tokens with
  | ⟨.symbol '.', _⟩ :: ⟨.word "first", _⟩ :: rest =>
    parseMeasurePathTail rest (false :: reversed)
  | ⟨.symbol '.', _⟩ :: ⟨.word "second", _⟩ :: rest =>
    parseMeasurePathTail rest (true :: reversed)
  | ⟨.symbol '.', _⟩ :: rest => expected "'first' or 'second'" rest
  | _ => .ok (reversed.reverse, tokens)

private def parseMeasurePath (tokens : List Token) (endToken : Lexeme) :
    Except String (List Bool × List Token) :=
  match tokens with
  | ⟨.word "first", _⟩ :: rest => parseMeasurePathTail rest [false]
  | ⟨.word "second", _⟩ :: rest => parseMeasurePathTail rest [true]
  | ⟨token, _⟩ :: _ =>
    if token == endToken then pure ([], tokens)
    else expected s!"'first', 'second', or {endToken.describe}" tokens
  | [] => expected s!"'first', 'second', or {endToken.describe}" tokens

private partial def parseMeasureDecls (tokens : List Token) (reversed : List MeasureDecl) :
    Except String (List MeasureDecl × List Token) := do
  match tokens with
  | ⟨.word "measure", _⟩ :: rest =>
    let (name, rest) ← parseName rest "a measure name"
    let (source, rest) ← parseName (← expect (.symbol '=') rest) "a measure source"
    let (path, rest) ← parseMeasurePath rest (.symbol ';')
    let rest ← expect (.symbol ';') rest
    parseMeasureDecls rest ({ name, source, path } :: reversed)
  | _ => return (reversed.reverse, ← expect (.symbol '}') tokens)

private partial def parseLinearCases (tokens : List Token) (reversed : List (String × OwnShape)) :
    Except String (List (String × OwnShape) × List Token) := do
  let parseCase := do
    let (tag, rest) ← parseName tokens "a linear type case tag"
    let rest ← expect (.symbol '(') rest
    let (payload, rest) ← parseOwnInput rest "a linear type case payload" parseOwnTypeName
    let rest ← expect (.symbol ')') rest
    let rest ← expect (.symbol ';') rest
    parseLinearCases rest ((tag, payload) :: reversed)
  match tokens with
  | ⟨.word "measure", _⟩ :: ⟨.symbol '(', _⟩ :: _ => parseCase
  | ⟨.symbol '}', _⟩ :: _ | ⟨.word "measure", _⟩ :: _ =>
    return (reversed.reverse, tokens)
  | _ => parseCase

private def parseLinearType (tokens : List Token) : Except String (LinearType × List Token) := do
  let (name, rest) ← parseName tokens "a linear type name"
  let rest ← expect (.symbol '{') rest
  let (cases, rest) ← parseLinearCases rest []
  let (measures, rest) ← parseMeasureDecls rest []
  return ({ name, cases, measures }, rest)

private partial def parseOwnCaps (tokens : List Token) (hint : OwnHint) :
    Except String (OwnHint × List Token) := do
  let cap (label : String) (line : Nat) (set : Bool) (rest : List Token) := do
    if set then throw s!"line {line}: duplicate '{label}' proof cap"
    expect (.paired '<' '=') rest
  let (hint, rest) ← match tokens with
    | ⟨.word "grant", line⟩ :: rest => do
      let (v, rest) ← parseExpr (← cap "grant" line hint.grant.isSome rest)
      pure ({ hint with grant := some v }, rest)
    | ⟨.word "extra_cells", line⟩ :: rest => do
      let (v, rest) ← parseExpr (← cap "extra_cells" line hint.extra.isSome rest)
      pure ({ hint with extra := some v }, rest)
    | ⟨.word "frames", line⟩ :: rest => do
      let (v, rest) ← parseNat (← cap "frames" line hint.frames.isSome rest)
      pure ({ hint with frames := some v }, rest)
    | ⟨.word "net_debit", line⟩ :: rest => do
      let (v, rest) ← parseExpr (← cap "net_debit" line hint.debit.isSome rest)
      pure ({ hint with debit := some v }, rest)
    | ⟨.word "growth", line⟩ :: rest => do
      let (v, rest) ← parseExpr (← cap "growth" line hint.growth.isSome rest)
      pure ({ hint with growth := some v }, rest)
    | _ => expected "'grant', 'extra_cells', 'frames', 'net_debit', or 'growth'" tokens
  match rest with
  | ⟨.symbol ',', _⟩ :: rest => parseOwnCaps rest hint
  | _ => return (hint, rest)

private def parseOwnHint (tokens : List Token) : Except String (OwnHint × List Token) := do
  match tokens with
  | ⟨.word "when", _⟩ :: rest =>
    let (name, rest) ← parseName rest "a word parameter name"
    let rest ← expect (.paired '=' '=') rest
    let (value, rest) ← parseOwnArg rest
    let hint : OwnHint := { guard := some (name, value) }
    match rest with
    | ⟨.word "infer", _⟩ :: rest => return (hint, rest)
    | _ => parseOwnCaps rest hint
  | ⟨.word "infer", line⟩ :: _ =>
    throw s!"line {line}: 'infer' requires a 'when' guard"
  | _ => parseOwnCaps tokens {}

private partial def parseInputMeasure (tokens : List Token) (reversed : List Bool) :
    Except String (MeasureSource × List Token) := do
  match tokens with
  | ⟨.word "first", _⟩ :: ⟨.symbol '.', _⟩ :: rest =>
    parseInputMeasure rest (false :: reversed)
  | ⟨.word "second", _⟩ :: ⟨.symbol '.', _⟩ :: rest =>
    parseInputMeasure rest (true :: reversed)
  | _ =>
    let (name, rest) ← parseName tokens "an input measure name"
    return (.input reversed.reverse name, rest)

private def parseMeasureClaim (tokens : List Token) :
    Except String (MeasureClaim × List Token) := do
  let (exitTag, rest) ← match tokens with
    | ⟨.word "on", _⟩ :: rest => do
      let (tag, rest) ← parseName rest "an exit tag"
      pure (some tag, rest)
    | _ => pure (none, tokens)
  let (target, rest) ← match rest with
    | ⟨.word "spare", _⟩ :: rest => pure ("spare", rest)
    | _ => do
      let (name, rest) ← parseName (← expect (.word "measure") rest) "a measure name"
      if name == "spare" then throw "'spare' is reserved for arrays"
      pure (name, rest)
  let (path, rest) ← parseMeasurePath rest (.paired '>' '=')
  let rest ← expect (.paired '>' '=') rest
  match rest with
  | ⟨.word "input", _⟩ :: ⟨.symbol '.', _⟩ :: rest =>
    let (source, rest) ← parseInputMeasure rest []
    return ({ exitTag, path, target, source }, rest)
  | _ =>
    let (width, rest) ← parseOwnArg rest
    return ({ exitTag, path, target, source := .word width }, rest)

private structure OwnProof where
  hints : List OwnHint := []
  measures : List MeasureClaim := []
  conditions : List ExitClaim := []
  exitBudgets : List (String × OwnHint) := []

private partial def parseOwnProof (tokens : List Token) (proof : OwnProof) :
    Except String (OwnProof × List Token) := do
  match tokens with
  | ⟨.symbol '}', _⟩ :: rest =>
    if proof.hints.isEmpty && proof.measures.isEmpty &&
        proof.conditions.isEmpty && proof.exitBudgets.isEmpty then
      expected "an owned proof clause" tokens
    else return (proof, rest)
  | ⟨.word "on", _⟩ :: ⟨.word exitTag, _⟩ :: ⟨.word "implies", _⟩ :: rest =>
    let (param, rest) ← parseName rest "a word parameter"
    let (positive, rest) ← match rest with
      | ⟨.symbol '>', _⟩ :: rest => pure (true, rest)
      | ⟨.paired '=' '=', _⟩ :: rest => pure (false, rest)
      | _ => expected "'> 0' or '== 0'" rest
    let rest ← expect (.number 0) rest
    let claim := { exitTag, param, positive : ExitClaim }
    parseOwnProof (← expect (.symbol ';') rest) { proof with conditions := claim :: proof.conditions }
  | ⟨.word "on", _⟩ :: _ :: ⟨.word "spare", _⟩ :: _
  | ⟨.word "on", _⟩ :: _ :: ⟨.word "measure", _⟩ :: _
  | ⟨.word "spare", _⟩ :: _
  | ⟨.word "measure", _⟩ :: _ =>
    let (claim, rest) ← parseMeasureClaim tokens
    parseOwnProof (← expect (.symbol ';') rest) { proof with measures := claim :: proof.measures }
  | ⟨.word "on", _⟩ :: ⟨.word tag, _⟩ :: rest =>
    let (caps, rest) ← parseOwnCaps rest {}
    parseOwnProof (← expect (.symbol ';') rest)
      { proof with exitBudgets := (tag, caps) :: proof.exitBudgets }
  | _ =>
    let (hint, rest) ← parseOwnHint tokens
    parseOwnProof (← expect (.symbol ';') rest) { proof with hints := hint :: proof.hints }

private def parseOwnFn (tokens : List Token) : Except String (OwnFn × List Token) := do
  let rest ← expect (.word "fn") tokens
  let (name, rest) ← parseName rest "an owned function name"
  let rest ← expect (.symbol '(') rest
  let (input, rest) ← parseOwnInput rest "an owned input type" parseOwnTypeName
  let (params, rest) ← parseCommaTail parseArrayParam rest []
  let rest ← expect (.symbol ')') rest
  let rest ← expect (.word "returns") rest
  let (output, rest) ← parseOwnShape rest "an owned output type" parseOwnTypeName
  let (proof, rest) ← match rest with
    | ⟨.word "prove", _⟩ :: rest =>
      parseOwnProof (← expect (.symbol '{') rest) {}
    | _ => pure ({}, rest)
  let rest ← expect (.symbol '{') rest
  let (body, rest) ← parseOwnBody rest []
  return ({ name, input, output, params, body, hints := proof.hints.reverse,
            measures := proof.measures.reverse,
            conditions := proof.conditions.reverse,
            exitBudgets := proof.exitBudgets.reverse }, rest)

private def parseArrayCall (tokens : List Token) :
    Except String (String × String × List Expr × List Token) := do
  let (fn, rest) ← parseName tokens "an array function name"
  let rest ← expect (.symbol '(') rest
  let (array, rest) ← parseName rest "an array parameter name"
  let (args, rest) ← parseCommaTail parseArrayExpr rest []
  let rest ← expect (.symbol ')') rest
  return (fn, array, args, rest)

private def parseArrayReturn (tokens : List Token) : Except String (Option Expr × List Token) := do
  match tokens with
  | ⟨.symbol ';', _⟩ :: rest => return (none, rest)
  | _ =>
    let (value, rest) ← parseArrayExpr tokens
    return (some value, ← expect (.symbol ';') rest)

private def parseCallDestination (tokens : List Token) : Except String (Option String × List Token) := do
  match tokens with
  | ⟨.word "into", _⟩ :: rest =>
    let (dest, rest) ← parseWordRef rest
    return (some dest, rest)
  | _ => return (none, tokens)

private def parseEmit (tokens : List Token) (condition : Option (String × Nat)) :
    Except String (ArrayStmt × List Token) := do
  let (array, rest) ← parseName tokens "an array parameter name"
  let (value, rest) ← parseArrayExpr rest
  return (.emit array value condition, ← expect (.symbol ';') rest)

mutual
  private partial def parseIndexExpr (tokens : List Token) :
      Except String (IndexExpr × List Token) := do
    let (first, rest) ← parseIndexProduct tokens
    parseChain (fun
      | '+' => some .add
      | '-' => some .sub
      | _ => none) parseIndexProduct first rest

  private partial def parseIndexProduct (tokens : List Token) :
      Except String (IndexExpr × List Token) := do
    let (first, rest) ← parseIndexAtom tokens
    parseIndexFactors first rest

  private partial def parseIndexFactors (acc : IndexExpr) (tokens : List Token) :
      Except String (IndexExpr × List Token) := do
    match tokens with
    | ⟨.symbol '*', _⟩ :: rest =>
      let (rhs, rest) ← parseIndexAtom rest
      parseIndexFactors (.mul acc rhs) rest
    | ⟨.symbol '/', _⟩ :: rest =>
      let (divisor, rest) ← parseNat rest
      parseIndexFactors (.div acc divisor) rest
    | _ => return (acc, tokens)

  private partial def parseIndexAtom (tokens : List Token) :
      Except String (IndexExpr × List Token) := do
    match tokens with
    | ⟨.number value, _⟩ :: rest => return (.lit value, rest)
    | ⟨.word "len", _⟩ :: ⟨.symbol '(', _⟩ :: _ =>
      let (array, rest) ← parseArrayLength tokens
      return (.length array, rest)
    | ⟨.word name, _⟩ :: rest => return (.var name, rest)
    | ⟨.symbol '(', _⟩ :: rest =>
      let (index, rest) ← parseIndexExpr rest
      return (index, ← expect (.symbol ')') rest)
    | _ => expected "an index expression" tokens
end

private def parseIndexedArray (tokens : List Token) :
    Except String (String × IndexExpr × List Token) := do
  let (array, rest) ← parseName tokens "an array parameter name"
  let rest ← expect (.symbol '[') rest
  let (index, rest) ← parseIndexExpr rest
  return (array, index, ← expect (.symbol ']') rest)

private def parseWordAssignment (tokens : List Token) :
    Except String (String × Expr × List Token) := do
  let (name, rest) ← parseWordRef tokens
  let rest ← expect (.symbol '=') rest
  let (value, rest) ← parseArrayExpr rest
  return (name, value, ← expect (.symbol ';') rest)

private def parseIndexStmt (tokens : List Token) (description := "an indexed loop statement or '}'") :
    Except String (IndexStmt × List Token) := do
  match tokens with
  | ⟨.word "load", _⟩ :: rest =>
    let (array, index, rest) ← parseIndexedArray rest
    let rest ← expect (.word "into") rest
    let (dest, rest) ← parseWordRef rest
    return (.load array index dest, ← expect (.symbol ';') rest)
  | ⟨.word "store", _⟩ :: rest =>
    let (array, index, rest) ← parseIndexedArray rest
    let (value, rest) ← parseArrayExpr rest
    return (.store array index value, ← expect (.symbol ';') rest)
  | ⟨.word "swap", _⟩ :: rest =>
    let (left, i, rest) ← parseIndexedArray rest
    let (right, j, rest) ← parseIndexedArray rest
    return (.swap left i right j, ← expect (.symbol ';') rest)
  | ⟨.word "set", _⟩ :: rest =>
    let (name, value, rest) ← parseWordAssignment rest
    return (.set name value, rest)
  | _ => expected description tokens

private partial def parseIndexBody (tokens : List Token) (reversed : List IndexStmt)
    (finalCall := false) : Except String (List IndexStmt × List Token) := do
  match tokens with
  | ⟨.symbol '}', _⟩ :: _ => return (reversed.reverse, tokens)
  | ⟨.word "call", _⟩ :: _ =>
    if finalCall then return (reversed.reverse, tokens)
    expected "an indexed statement or '}'" tokens
  | _ =>
    let (stmt, rest) ← parseIndexStmt tokens
    parseIndexBody rest (stmt :: reversed) finalCall

private def parseIndexBlock (tokens : List Token) :
    Except String (List IndexStmt × List Token) := do
  let rest ← expect (.symbol '{') tokens
  let (body, rest) ← parseIndexBody rest []
  return (body, ← expect (.symbol '}') rest)

private def parseRangeStart (lo : Nat) (tokens : List Token) : Except String (List Token) := do
  let rest ← expect (.number lo) tokens
  let rest ← expect (.symbol '.') rest
  expect (.symbol '.') rest

private def parsePrefixes (cursor : String) (tokens : List Token) :
    Except String (ArrayStmt × List Token) := do
  let (array, rest) ← parseArrayLength (← parseRangeStart 1 tokens)
  let rest ← expect (.symbol '{') rest
  let (body, rest) ← parseIndexBody rest [] true
  let rest ← expect (.word "call") rest
  let (fn, rest) ← parseName rest "a prefix helper"
  let rest ← expect (.symbol '(') rest
  let rest ← expect (.word array) rest
  let rest ← expect (.symbol '[') rest
  let rest ← parseRangeStart 0 rest
  let rest ← expect (.word cursor) rest
  let rest ← expect (.symbol ']') rest
  let rest ← expect (.symbol ')') rest
  let rest ← expect (.symbol ';') rest
  return (.prefixes cursor array body fn, ← expect (.symbol '}') rest)

private def parseIndexLoop (cursor : String) (tokens : List Token) :
    Except String (ArrayStmt × List Token) := do
  let (array, rest) ← parseArrayLength (← parseRangeStart 0 tokens)
  let (divisor, rest) ← match rest with
    | ⟨.symbol '/', _⟩ :: rest => parseNat rest
    | _ => pure (1, rest)
  let (body, rest) ← parseIndexBlock rest
  return (.indexed cursor array divisor body, rest)

mutual
  private partial def parseDescentBlock (tokens : List Token) :
      Except String (DescentStmt × List Token) := do
    let rest ← expect (.symbol '{') tokens
    let (body, rest) ← parseDescentBody rest
    return (body, ← expect (.symbol '}') rest)

  private partial def parseDescentArms (tokens : List Token) :
      Except String (DescentStmt × DescentStmt × List Token) := do
    let (yes, rest) ← parseDescentBlock tokens
    let rest ← expect (.word "else") rest
    let (no, rest) ← parseDescentBlock rest
    return (yes, no, rest)

  private partial def parseDescentBody (tokens : List Token) :
      Except String (DescentStmt × List Token) := do
    match tokens with
    | ⟨.word "if", _⟩ :: ⟨.word "index", _⟩ :: ⟨.word name, _⟩ :: rest =>
      let rest ← expect (.symbol '=') rest
      let (index, rest) ← parseIndexExpr rest
      let (yes, no, rest) ← parseDescentArms rest
      return (.probe name index yes no, rest)
    | ⟨.word "if", _⟩ :: rest =>
      let (test, rest) ← parseArrayExpr rest
      let (yes, no, rest) ← parseDescentArms rest
      return (.branch test yes no, rest)
    | ⟨.word "next", _⟩ :: rest =>
      let (name, rest) ← parseName rest "an index name"
      return (.next name, ← expect (.symbol ';') rest)
    | ⟨.word "break", _⟩ :: rest => return (.stop, ← expect (.symbol ';') rest)
    | _ =>
      let (op, rest) ← parseIndexStmt tokens
        "an indexed operation, 'if', 'next', or 'break' in an indexed traversal"
      let (body, rest) ← parseDescentBody rest
      return (.step op body, rest)
end

private def parseWalk (up : Bool) (tokens : List Token) : Except String (ArrayStmt × List Token) := do
  let (cursor, rest) ← parseName tokens "a traversal cursor name"
  let rest ← expect (.word "in") rest
  let (array, rest) ← parseName rest "an array parameter name"
  let (body, rest) ← parseDescentBlock rest
  return ((if up then ArrayStmt.ascend else ArrayStmt.descend) cursor array body, rest)

/-- Both scan modifiers are contextual. A complete limit clause can
    follow an array whose name happens to be "reverse". -/
private def parseScanSource (tokens : List Token) : Except String (Bool × String × List Token) := do
  let (first, rest) ← parseName tokens "an array parameter name"
  if first == "reverse" then
    if let ⟨.word "limit", _⟩ :: tail := rest then
      if let .ok (_, ⟨.symbol '{', _⟩ :: _) := parseWordOperand parseWordRef tail then
        return (false, first, rest)
    if let ⟨.word name, _⟩ :: tail := rest then return (true, name, tail)
  return (false, first, rest)

mutual
  private partial def parseArrayFnBody (tokens : List Token) (reversed : List ArrayStmt) :
      Except String (List ArrayStmt × List Token) := do
    match tokens with
    | ⟨.symbol '}', _⟩ :: rest => return (reversed.reverse, rest)
    | ⟨.eof, _⟩ :: _ | [] => expected "'}' to close the array function block" tokens
    | _ =>
      let (stmt, rest) ← parseArrayStmt tokens
      parseArrayFnBody rest (stmt :: reversed)

  private partial def parseArrayStmt (tokens : List Token) :
      Except String (ArrayStmt × List Token) := do
    match tokens with
    | ⟨.word "if", _⟩ :: ⟨.word "index", _⟩ :: ⟨.word cursor, _⟩ :: rest =>
      let rest ← expect (.symbol '=') rest
      let (offset, rest) ← parseArrayExpr rest
      let rest ← expect (.word "in") rest
      let (array, rest) ← parseName rest "an array parameter name"
      let (hit, rest) ← parseIndexBlock rest
      let rest ← expect (.word "else") rest
      let (miss, rest) ← parseIndexBlock rest
      return (.atIndex cursor array offset hit miss, rest)
    | ⟨.word "if", _⟩ :: ⟨.word "len", _⟩ :: ⟨.symbol '(', _⟩ :: rest =>
      let (array, rest) ← parseName rest "an array parameter name"
      let rest ← expect (.symbol ')') rest
      let rest ← expect (.symbol '<') rest
      let (limit, rest) ← parseName rest "a word parameter name"
      let rest ← expect (.symbol '{') rest
      let (below, rest) ← parseArrayFnBody rest []
      let rest ← expect (.word "else") rest
      let rest ← expect (.symbol '{') rest
      let (full, rest) ← parseArrayFnBody rest []
      return (.ifLength array limit below full, rest)
    | ⟨.word "if", _⟩ :: rest =>
      let (word, rest) ← parseWordRef rest
      let rest ← expect (.paired '=' '=') rest
      let (value, rest) ← parseNat rest
      let rest ← expect (.symbol '{') rest
      match rest with
      | ⟨.word "emit", _⟩ :: rest =>
        let (emit, rest) ← parseEmit rest (some (word, value))
        return (emit, ← expect (.symbol '}') rest)
      | _ =>
        let rest ← expect (.word "return") rest
        let (result, rest) ← parseArrayReturn rest
        return (.guardEq word value result, ← expect (.symbol '}') rest)
    | ⟨.word "try", _⟩ :: ⟨.word "call", _⟩ :: rest =>
      let (fn, array, args, rest) ← parseArrayCall rest
      let (dest, rest) ← parseCallDestination rest
      let rest ← expect (.word "else") rest
      let rest ← expect (.word "return") rest
      return (.tryCall fn array args dest, ← expect (.symbol ';') rest)
    | ⟨.word "try", _⟩ :: rest =>
      let rest ← expect (.word "reserve") rest
      let (array, rest) ← parseName rest "an array parameter name"
      let rest ← expect (.word "else") rest
      let rest ← expect (.word "return") rest
      return (.reserve array, ← expect (.symbol ';') rest)
    | ⟨.word "ascend", _⟩ :: rest => parseWalk true rest
    | ⟨.word "descend", _⟩ :: rest => parseWalk false rest
    | ⟨.word "for", _⟩ :: ⟨.word cursor, _⟩ :: ⟨.word "in", _⟩ ::
        ⟨.word "reverse", _⟩ :: (rest@(⟨.number _, _⟩ :: _)) =>
      parsePrefixes cursor rest
    | ⟨.word "for", _⟩ :: ⟨.word cursor, _⟩ :: ⟨.word "in", _⟩ ::
        (rest@(⟨.number _, _⟩ :: _)) =>
      parseIndexLoop cursor rest
    | ⟨.word "for", _⟩ :: rest =>
      let (item, rest) ← parseName rest "an item name"
      let rest ← expect (.word "in") rest
      let (reverse, array, rest) ← parseScanSource rest
      match rest with
      | ⟨.symbol ',', _⟩ :: rest =>
        if reverse then throw "reverse requires a single mutable array"
        let (y, rest) ← parseName rest "an item name"
        let rest ← expect (.word "in") rest
        let (right, rest) ← parseName rest "an array parameter name"
        let rest ← expect (.word "prefer") rest
        let (predicate, rest) ← parseArrayExpr rest
        let rest ← expect (.word "as") rest
        let (chosen, rest) ← parseName rest "an item name"
        let rest ← expect (.symbol '{') rest
        let (body, rest) ← parseArrayFnBody rest []
        return (.drain item array y right predicate chosen body, rest)
      | _ =>
        let (limit, rest) ← match rest with
          | ⟨.word "limit", _⟩ :: tail => do
            let (arg, tail) ← parseWordOperand parseWordRef tail
            pure (some arg, tail)
          | _ => pure (none, rest)
        let rest ← expect (.symbol '{') rest
        let (body, rest) ← parseArrayFnBody rest []
        return (.each item array body reverse limit, rest)
    | ⟨.word "partition", _⟩ :: rest =>
      let (item, rest) ← parseName rest "an item name"
      let rest ← expect (.word "in") rest
      let (array, rest) ← parseName rest "an array parameter name"
      let rest ← expect (.word "while") rest
      let (predicate, rest) ← parseArrayExpr rest
      let rest ← expect (.word "into") rest
      let (dest, rest) ← parseWordRef rest
      return (.partition item array predicate dest, ← expect (.symbol ';') rest)
    | ⟨.word "mac", _⟩ :: rest =>
      let (item, rest) ← parseName rest "an item name"
      let (factor, rest) ← parseWordRef rest
      let (carry, rest) ← parseWordRef rest
      return (.mac item factor carry, ← expect (.symbol ';') rest)
    | ⟨.word "push", _⟩ :: rest =>
      let (array, rest) ← parseName rest "an array parameter name"
      let (word, rest) ← parseWordRef rest
      return (.push array word, ← expect (.symbol ';') rest)
    | ⟨.word "set", _⟩ :: rest =>
      let (name, value, rest) ← parseWordAssignment rest
      return (.set name value, rest)
    | ⟨.word "call", _⟩ :: rest =>
      let (fn, array, args, rest) ← parseArrayCall rest
      let (dest, rest) ← parseCallDestination rest
      return (.call fn array args dest, ← expect (.symbol ';') rest)
    | ⟨.word "emit", _⟩ :: rest => parseEmit rest none
    | ⟨.word "commit", _⟩ :: rest =>
      let (array, rest) ← parseName rest "an array parameter name"
      let rest ← expect (.symbol '(') rest
      let (field, rest) ← parseArrayExpr rest
      let (fields, rest) ← parseCommaTail parseArrayExpr rest [field]
      let rest ← expect (.symbol ')') rest
      return (.commit array fields, ← expect (.symbol ';') rest)
    | ⟨.word "return", _⟩ :: ⟨.word "call", _⟩ :: (rest@(⟨.word _, _⟩ :: _)) =>
      let (fn, array, args, rest) ← parseArrayCall rest
      return (.forward fn array args, ← expect (.symbol ';') rest)
    | ⟨.word "return", _⟩ :: rest =>
      let (value, rest) ← parseArrayReturn rest
      return (.ret value, rest)
    | _ => expected "an array function statement or '}'" tokens
end

private def parseArrayBudget (tokens : List Token) : Except String (Option Cost × List Token) := do
  match tokens with
  | ⟨.word "infer", _⟩ :: rest => return (none, rest)
  | ⟨.word "at_most", _⟩ :: rest =>
    let (budget, rest) ← parseCost rest
    return (some budget, rest)
  | _ => expected "'infer' or 'at_most'" tokens

private partial def parseArrayInputs (tokens : List Token) (reversed : List String) :
    Except String (List String × List Token) := do
  match tokens with
  | ⟨.symbol ',', _⟩ :: ⟨.word "array", _⟩ :: rest =>
    let (name, rest) ← parseName rest "a read-only array parameter name"
    parseArrayInputs rest (name :: reversed)
  | _ => return (reversed.reverse, tokens)

private def parseLocal (tokens : List Token) : Except String ((String × Expr) × List Token) := do
  let (name, rest) ← parseName tokens "a local name"
  let rest ← expect (.symbol '=') rest
  let (value, rest) ← parseArrayExpr rest
  return ((name, value), ← expect (.symbol ';') rest)

private partial def parseMembers (tokens : List Token) (reversed : List (String × Expr)) :
    Except String (List (String × Expr) × List Token) := do
  match tokens with
  | ⟨.symbol '}', _⟩ :: rest => return (reversed, rest)
  | _ =>
    let ((name, value), rest) ← parseLocal tokens
    if reversed.any (·.1 == name) then
      return ← expected "a distinct state member name" tokens
    parseMembers rest ((name, value) :: reversed)

private partial def parseLocals (tokens : List Token) (names : List String)
    (reversed : List (String × Expr)) : Except String (List (String × Expr) × List Token) := do
  match tokens with
  | ⟨.word "let", _⟩ :: rest =>
    let ((name, value), next) ← parseLocal rest
    if names.contains name then
      return ← expected "a distinct local name" rest
    parseLocals next (name :: names) ((name, value) :: reversed)
  | ⟨.word "state", _⟩ :: rest =>
    let (name, next) ← parseName rest "a state name"
    if names.contains name then
      return ← expected "a distinct state name" rest
    let next ← expect (.symbol '{') next
    let (members, next) ← parseMembers next []
    let members := members.map (fun (member, value) => (name ++ "." ++ member, value))
    parseLocals next (name :: names) (members ++ reversed)
  | _ => return (reversed.reverse, tokens)

private def parseArrayFnHead (tokens : List Token) : Except String (ArrayFn × List Token) := do
  let (name, rest) ← parseName tokens
  let rest ← expect (.symbol '(') rest
  let rest ← expect (.word "mut") rest
  let rest ← expect (.word "array") rest
  let (array, rest) ← parseName rest "an array parameter name"
  let (inputs, rest) ← parseArrayInputs rest []
  let (params, rest) ← parseCommaTail parseArrayParam rest []
  let rest ← expect (.symbol ')') rest
  let (returnsWord, rest) ← match rest with
    | ⟨.word "returns", _⟩ :: rest => pure (true, ← expect (.word "word") rest)
    | _ => pure (false, rest)
  return ({ name, array, params, budget := none, body := [], returnsWord, inputs },
    ← expect (.word "steps") rest)

private def parseArrayFn (tokens : List Token) : Except String (ArrayFn × List Token) := do
  let (fn, rest) ← parseArrayFnHead tokens
  let (budget, rest) ← parseArrayBudget rest
  let rest ← expect (.symbol '{') rest
  let (locals, rest) ← parseLocals rest (fn.array :: fn.inputs ++ fn.params) []
  let (body, rest) ← parseArrayFnBody rest []
  return ({ fn with budget, body, locals }, rest)

private def parseStreamContract (tokens : List Token) : Except String (ArrayFn × List Token) := do
  let rest ← expect (.word "fn") tokens
  let (fn, rest) ← parseArrayFnHead rest
  let rest ← expect (.word "at_most") rest
  let (budget, rest) ← parseCost rest
  let (frames, rest) ← parseCapacity "frames" rest
  let rest ← expect (.word "append") rest
  let rest ← expect (.word "capped") rest
  let (limit, rest) ← parseName rest "a word parameter name"
  let rest ← expect (.word "on") rest
  let rest ← expect (.word "full") rest
  let rest ← expect (.word "steps") rest
  let rest ← expect (.word "at_most") rest
  let (refusal, rest) ← parseNat rest "a natural number for the refusal step bound"
  let rest ← expect (.symbol '=') rest
  let (target, rest) ← parseName rest "an array function name"
  return ({ fn with budget := some budget, contract := some { target, frames, limit, refusal } },
    ← expect (.symbol ';') rest)

/-- Libraries and pools have the same declaration region after imports.
    Preserve source order within each dependency chain. The linker checks
    array helpers before the owning functions that borrow them. -/
private partial def parseDeclarations (tokens : List Token) (types : List LinearType)
    (owners : List OwnFn) (functions : List ArrayFn) :
    Except String (List LinearType × List OwnFn × List ArrayFn × List Token) := do
  match tokens with
  | ⟨.word "fn", _⟩ :: rest =>
    let (fn, rest) ← parseArrayFn rest
    parseDeclarations rest types owners (fn :: functions)
  | ⟨.word "contract", _⟩ :: rest =>
    let (fn, rest) ← parseStreamContract rest
    parseDeclarations rest types owners (fn :: functions)
  | ⟨.word "own", _⟩ :: rest =>
    let (fn, rest) ← parseOwnFn rest
    parseDeclarations rest types (fn :: owners) functions
  | ⟨.word "linear", _⟩ :: rest =>
    let (decl, rest) ← parseLinearType rest
    parseDeclarations rest (decl :: types) owners functions
  | ⟨.word "exits", _⟩ :: rest =>
    let (decl, rest) ← parseLinearType rest
    parseDeclarations rest ({ decl with publicCases := true } :: types) owners functions
  | _ => return (types.reverse, owners.reverse, functions.reverse, tokens)

private partial def parseImports (tokens : List Token) (reversed : List String) :
    Except String (List String × List Token) := do
  match tokens with
  | ⟨.word "use", _⟩ :: rest =>
    let (path, rest) ← parseText rest
    let rest ← expect (.symbol ';') rest
    parseImports rest (path :: reversed)
  | _ => return (reversed.reverse, tokens)

private partial def parsePoolInputs (tokens : List Token) (reversed : List String) :
    Except String (List String × List Token) := do
  match tokens with
  | ⟨.symbol ',', _⟩ :: ⟨.word "word", _⟩ :: ⟨.word _, _⟩ :: _ =>
    return (reversed.reverse, tokens)
  | ⟨.symbol ',', _⟩ :: ⟨.word name, _⟩ :: rest =>
    parsePoolInputs rest (name :: reversed)
  | _ => return (reversed.reverse, tokens)

private def parsePoolArg (tokens : List Token) : Except String (PoolArg × List Token) := do
  match tokens with
  | ⟨.word "word", _⟩ :: ⟨.word name, _⟩ :: rest => return (.word name, rest)
  | _ =>
    let (value, rest) ← parseNat tokens "a natural number word argument"
    return (.lit value, rest)

mutual
  private partial def parseOp (tokens : List Token) : Except String (Op × List Token) := do
    let count (ctor : Nat → Op) (rest : List Token) := do
      let (amount, rest) ← parseNat rest
      return (ctor amount, rest)
    let named (ctor : String → Op) (rest : List Token) := do
      let (name, rest) ← parseName rest "a handle name"
      return (ctor name, rest)
    let namedCount (ctor : String → Nat → Op) (rest : List Token) := do
      let (name, rest) ← parseName rest "a handle name"
      count (ctor name) rest
    let arrayOperands (ctor : String → Nat → Nat → Op) (first second : String)
        (rest : List Token) := do
      let (name, rest) ← parseName rest "an array handle name"
      let (a, rest) ← parseNat rest first
      let (b, rest) ← parseNat rest second
      return (ctor name a b, rest)
    let wordAssignment (ctor : String → PoolExpr → Op) (rest : List Token) := do
      let (name, rest) ← parseName rest "a pool word name"
      let rest ← expect (.symbol '=') rest
      let (value, rest) ← parsePoolExpr rest
      return (ctor name value, rest)
    match tokens with
    | ⟨.word "word", _⟩ :: rest => wordAssignment .word rest
    | ⟨.word "set", _⟩ :: rest => wordAssignment .assign rest
    | ⟨.word "if", _⟩ :: rest =>
      let (test, rest) ← parsePoolExpr rest
      let rest ← expect (.paired '=' '=') rest
      let (value, rest) ← parseNat rest
      let (yes, rest) ← parsePoolBody (← expect (.symbol '{') rest) []
      let rest ← expect (.word "else") rest
      let (no, rest) ← parsePoolBody (← expect (.symbol '{') rest) []
      return (.branch test value yes no, rest)
    | ⟨.word "draw", _⟩ :: rest => count .draw rest
    | ⟨.word "release", _⟩ :: rest => count .release rest
    | ⟨.word "burn", _⟩ :: rest => count .burn rest
    | ⟨.word "queue", _⟩ :: rest => named .queue rest
    | ⟨.word "array", _⟩ :: rest => named .array rest
    | ⟨.word "push", _⟩ :: rest => namedCount .push rest
    | ⟨.word "pop", _⟩ :: rest => named .pop rest
    | ⟨.word "read", _⟩ :: rest => namedCount .read rest
    | ⟨.word "write", _⟩ :: rest =>
      arrayOperands .write "a natural number index" "a natural number value" rest
    | ⟨.word "muladd", _⟩ :: rest =>
      arrayOperands .muladd "a natural number factor" "a natural number addend" rest
    | ⟨.word "move", _⟩ :: rest =>
      let (name, rest) ← parseName rest "a source handle name"
      let (dest, rest) ← parseName rest "a destination handle name"
      return (.move name dest, rest)
    | ⟨.word "drop", _⟩ :: rest => named .drop rest
    | ⟨.word "spawn", _⟩ :: rest =>
      let (name, rest) ← parseName rest "a job name"
      let (fn, rest) ← parseName rest
      let rest ← expect (.symbol '(') rest
      let (n, rest) ← parseNat rest "a natural number for n"
      let rest ← expect (.symbol ',') rest
      match rest with
      | ⟨.word "pop", _⟩ :: rest =>
        let (queue, rest) ← parseName rest "a source queue name"
        return (.spawnFrom name fn n queue, ← expect (.symbol ')') rest)
      | _ =>
        let (x, rest) ← parseNat rest "a natural number or 'pop' for the initial register"
        return (.spawn name fn n x, ← expect (.symbol ')') rest)
    | ⟨.word "grant", _⟩ :: rest => namedCount .grant rest
    | ⟨.word "dispatch", _⟩ :: rest => named .dispatch rest
    | ⟨.word "cancel", _⟩ :: rest => named .cancel rest
    | ⟨.word "let", _⟩ :: rest =>
      let (dest, rest) ← parseOwnShape rest "a destination handle name"
      let rest ← expect (.symbol '=') rest
      let rest ← expect (.word "call") rest
      let (fn, rest) ← parseName rest "an owned function name"
      let rest ← expect (.symbol '(') rest
      let (source, rest) ← parseOwnInput rest "a source handle name"
      let (args, rest) ← parseCommaTail parsePoolArg rest []
      return (.bindOwner dest fn source args, ← expect (.symbol ')') rest)
    | ⟨.word "call", _⟩ :: rest =>
      let (fn, rest) ← parseName rest "an array function name"
      let rest ← expect (.symbol '(') rest
      let (array, rest) ← parseName rest "an array handle name"
      let (inputs, rest) ← parsePoolInputs rest []
      let (args, rest) ← parseCommaTail parsePoolArg rest []
      let rest ← expect (.symbol ')') rest
      let (delivery, success, rest) ← parsePoolThen rest
      let (fallback, rest) ← match rest with
        | ⟨.word "else", _⟩ :: rest => do
          let (fallback, rest) ← parsePoolBody (← expect (.symbol '{') rest) []
          pure (some fallback, rest)
        | _ => pure (none, rest)
      let literals : Option (List Nat) := args.mapM fun
        | .lit value => some value
        | .word _ => none
      let legacyCall (values : List Nat) (pushTo : Option String) :=
        if inputs.isEmpty then Op.invoke fn array values fallback pushTo
        else Op.stream fn array inputs values fallback pushTo
      let op := match literals, success, delivery with
        | some values, none, .discard => legacyCall values none
        | some values, none, .push dest => legacyCall values (some dest)
        | _, _, _ => Op.apply fn array inputs args delivery (success.getD []) fallback
      return (op, rest)
    | _ => expected "a pool operation or '}'" tokens

  private partial def parsePoolThen (tokens : List Token) :
      Except String (Delivery × Option (List Op) × List Token) := do
    let ⟨.word "then", _⟩ :: rest := tokens | return (.discard, none, tokens)
    let (delivery, rest) ← match rest with
      | ⟨.symbol '{', _⟩ :: _ => pure (.discard, rest)
      | ⟨.word "word", _⟩ :: rest => do
        let (dest, rest) ← parseName rest "a pool word name"
        pure (.bind dest, rest)
      | _ => do
        let rest ← expect (.word "push") rest
        let (dest, rest) ← parseName rest "a destination handle name"
        pure (.push dest, rest)
    match rest with
    | ⟨.symbol '{', _⟩ :: rest =>
      let (success, rest) ← parsePoolBody rest []
      return (delivery, some success, rest)
    | _ => return (delivery, none, rest)

  private partial def parsePoolBody (tokens : List Token) (reversed : List Op) :
      Except String (List Op × List Token) := do
    match tokens with
    | ⟨.symbol '}', _⟩ :: rest => return (reversed.reverse, rest)
    | ⟨.eof, _⟩ :: _ | [] => expected "'}' to close the pool" tokens
    | _ =>
      let (op, rest) ← parseOp tokens
      let rest ← expect (.symbol ';') rest
      parsePoolBody rest (op :: reversed)
end

private def parsePoolDecl (tokens : List Token) : Except String (Pool × List Token) := do
  let (steps, rest) ← parseCapacity "steps" tokens
  let (cells, rest) ← parseCapacity "cells" rest
  let (slots, rest) ← parseCapacity "slots" rest
  let (frames, rest) ← parseCapacity "frames" rest
  let rest ← expect (.symbol '{') rest
  let (imports, rest) ← parseImports rest []
  let (types, owners, functions, rest) ← parseDeclarations rest [] [] []
  let (body, rest) ← parsePoolBody rest []
  return ({ steps, cells, slots, frames, body, functions, imports, types, owners }, rest)

private def parseCount (tokens : List Token) : Except String (Count × List Token) := do
  match tokens with
  | ⟨.number value, _⟩ :: rest => return (.lit value, rest)
  | ⟨.word "min", _⟩ :: rest =>
    let rest ← expect (.symbol '(') rest
    let (value, rest) ← parseExpr rest
    let rest ← expect (.symbol ',') rest
    let (limit, rest) ← parseNat rest "a natural number literal for the upper bound"
    return (.capped value limit, ← expect (.symbol ')') rest)
  | _ => expected "a natural number literal or 'min(expression, limit)'" tokens

private def sequenceStmts (reversed : List Stmt) : Stmt :=
  match reversed with
  | [] => .skip
  | last :: earlier => earlier.foldl (fun tail stmt => .seq stmt tail) last

mutual
  private partial def parseStmts (tokens : List Token) (reversed : List Stmt) :
      Except String (Stmt × List Token) := do
    match tokens with
    | ⟨.symbol '}', _⟩ :: rest => return (sequenceStmts reversed, rest)
    | ⟨.eof, _⟩ :: _ | [] => expected "'}' to close the terminal command block" tokens
    | _ =>
      let (stmt, rest) ← parseStmt tokens
      parseStmts rest (stmt :: reversed)

  private partial def parseTerminalBlock (tokens : List Token) :
      Except String (Stmt × List Token) := do
    let rest ← expect (.symbol '{') tokens
    parseStmts rest []

  private partial def parseStmt (tokens : List Token) : Except String (Stmt × List Token) := do
    match tokens with
    | ⟨.word "set", _⟩ :: rest =>
      let (name, rest) ← parseName rest "a state field name"
      let rest ← expect (.symbol '=') rest
      let (value, rest) ← parseExpr rest
      return (.set name value, ← expect (.symbol ';') rest)
    | ⟨.word "say", _⟩ :: rest =>
      let (value, rest) ← parseText rest
      return (.say value, ← expect (.symbol ';') rest)
    | ⟨.word "show", _⟩ :: rest =>
      let (label, rest) ← parseText rest
      let (value, rest) ← parseExpr rest
      return (.showNum label value, ← expect (.symbol ';') rest)
    | ⟨.word "if", _⟩ :: rest =>
      let (left, rest) ← parseExpr rest
      let (op, rest) ← parseCmp rest
      let (right, rest) ← parseExpr rest
      let (yes, rest) ← parseTerminalBlock rest
      match rest with
      | ⟨.word "else", _⟩ :: rest =>
        let (no, rest) ← parseTerminalBlock rest
        return (.branch op left right yes no, rest)
      | _ => return (.branch op left right yes .skip, rest)
    | ⟨.word "repeat", _⟩ :: rest =>
      let (count, rest) ← parseCount rest
      let (body, rest) ← parseTerminalBlock rest
      return (.times count body, rest)
    | ⟨.word "call", _⟩ :: rest =>
      let (name, rest) ← parseName rest
      let rest ← expect (.symbol '(') rest
      let (n, rest) ← parseCount rest
      let rest ← expect (.symbol ',') rest
      let (x, rest) ← parseExpr rest
      let rest ← expect (.symbol ')') rest
      let rest ← expect (.word "into") rest
      let (dest, rest) ← parseName rest "a destination state field name"
      return (.call name n x dest, ← expect (.symbol ';') rest)
    | ⟨.word "stop", _⟩ :: rest => return (.stop, ← expect (.symbol ';') rest)
    | _ => expected "a terminal command or '}'" tokens
end

private partial def parseFields (tokens : List Token) (reversed : List (String × Nat)) :
    Except String (List (String × Nat) × List Token) := do
  match tokens with
  | ⟨.word "state", _⟩ :: rest =>
    let (name, rest) ← parseName rest "a state field name"
    let rest ← expect (.symbol '=') rest
    let (value, rest) ← parseNat rest
    let rest ← expect (.symbol ';') rest
    parseFields rest ((name, value) :: reversed)
  | _ => return (reversed.reverse, tokens)

private def parseHandler (tokens : List Token) : Except String (Handler × List Token) := do
  let rest ← expect (.word "on") tokens
  let (name, rest) ← parseName rest "a handler name"
  let (param, rest) := match rest with
    | ⟨.word parameter, _⟩ :: rest => (some parameter, rest)
    | _ => (none, rest)
  let (body, rest) ← parseTerminalBlock rest
  return ({ name, param, body }, rest)

private partial def parseHandlers (tokens : List Token) (reversed : List Handler) :
    Except String (List Handler × List Token) := do
  match tokens with
  | ⟨.symbol '}', _⟩ :: rest => return (reversed.reverse, rest)
  | ⟨.word "on", _⟩ :: _ =>
    let (handler, rest) ← parseHandler tokens
    parseHandlers rest (handler :: reversed)
  | _ => expected "'on' or '}'" tokens

private def parseTerminalDecl (tokens : List Token) : Except String (Terminal × List Token) := do
  let (name, rest) ← parseName tokens "a terminal name"
  let (steps, rest) ← parseCapacity "steps" rest
  let (frames, rest) ← parseCapacity "frames" rest
  let rest ← expect (.symbol '{') rest
  let (fields, rest) ← parseFields rest []
  let rest ← expect (.word "start") rest
  let (start, rest) ← parseTerminalBlock rest
  let (first, rest) ← parseHandler rest
  let (handlers, rest) ← parseHandlers rest [first]
  return ({ name, steps, frames, fields, start, handlers }, rest)

private partial def parseTopLevel (tokens : List Token) (reversed : List Decl) :
    Except String (List Decl × Driver) := do
  match tokens with
  | ⟨.word "fn", _⟩ :: _ =>
    let (decl, rest) ← parseDecl tokens
    parseTopLevel rest (decl :: reversed)
  | ⟨.word "pool", _⟩ :: rest =>
    let (pool, rest) ← parsePoolDecl rest
    let _ ← expect .eof rest
    return (reversed.reverse, .pool pool)
  | ⟨.word "terminal", _⟩ :: rest =>
    let (terminal, rest) ← parseTerminalDecl rest
    let _ ← expect .eof rest
    return (reversed.reverse, .terminal terminal)
  | [⟨.eof, _⟩] =>
    if reversed.isEmpty then expected "'fn', 'pool', or 'terminal'" tokens
    else return (reversed.reverse, .none)
  | _ => expected "'fn', 'pool', or 'terminal'" tokens

/-- Parse functions and an optional pool or terminal. -/
def parseFile (src : String) : Except String (List Decl × Driver) := do
  let tokens ← tokenize src.toList 1 []
  parseTopLevel tokens []

/-- Parse a function-only or pool file. -/
def parseSource (src : String) : Except String (List Decl × Option Pool) := do
  let (decls, driver) ← parseFile src
  match driver with
  | .none => return (decls, none)
  | .pool pool => return (decls, some pool)
  | .terminal _ => .error "expected a function or pool file, found a terminal declaration"

/-- Parse a source file containing only function declarations. -/
def parse (src : String) : Except String (List Decl) := do
  let (decls, driver) ← parseFile src
  match driver with
  | .none => return decls
  | .pool _ => .error "expected a function-only file, found a pool declaration"
  | .terminal _ => .error "expected a function-only file, found a terminal declaration"

/-- Parse a pool and its preceding function declarations. -/
def parsePool (src : String) : Except String (List Decl × Pool) := do
  let (decls, .pool pool) ← parseFile src
    | .error "expected a pool declaration"
  return (decls, pool)

/-- Parse a library's imports and declarations without a pool wrapper. -/
def parseModule (src : String) :
    Except String (List String × List LinearType × List OwnFn × List ArrayFn) := do
  let tokens ← tokenize src.toList 1 []
  let (imports, rest) ← parseImports tokens []
  let (types, owners, functions, rest) ← parseDeclarations rest [] [] []
  let _ ← expect .eof rest
  return (imports, types, owners, functions)

/-- Parse a library's imports and array functions without a pool wrapper. -/
def parseLibrary (src : String) : Except String (List String × List ArrayFn) := do
  let (imports, [], [], functions) ← parseModule src
    | throw "expected only array functions"
  return (imports, functions)

/-- Parse a terminal and its preceding function declarations. -/
def parseTerminal (src : String) : Except String (List Decl × Terminal) := do
  let (decls, .terminal terminal) ← parseFile src
    | .error "expected a terminal declaration"
  return (decls, terminal)

/-- Parse one complete cost expression, without a contract keyword. -/
def parseCostExpr (src : String) : Except String Cost := do
  let tokens ← tokenize src.toList 1 []
  let (cost, rest) ← parseCost tokens
  let _ ← expect .eof rest
  return cost

/-- Parse a scalar or entry-dependent cost as an upper-bound contract. -/
def parseBudget (src : String) : Except String Contract := do
  let tokens ← tokenize src.toList 1 []
  let (contract, rest) ← parseContractCost .atMost .atMostCases tokens
  let _ ← expect .eof rest
  return contract

end V
