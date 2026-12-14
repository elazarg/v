import V.TerminalSyntax
import V.Parser.Expressions

namespace V.Parser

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

mutual
  private partial def parseStmts (tokens : List Token) : Except String (Stmt × List Token) :=
    parseSequence "terminal command block" parseStmt .skip .seq tokens

  private partial def parseTerminalBlock (tokens : List Token) :
      Except String (Stmt × List Token) := do
    let rest ← expect (.symbol '{') tokens
    parseStmts rest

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

def parseTerminalDecl (tokens : List Token) : Except String (Terminal × List Token) := do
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

end V.Parser
