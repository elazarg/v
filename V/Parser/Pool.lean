import V.Parser.Ownership
import V.Parser.Array

namespace V.Parser

structure Preamble where
  imports : List String
  exports : Option (Nat × List String)
  types : List LinearType
  owners : List OwnFn
  functions : List ArrayFn
  words : List WordFn

private partial def wordPromises (tokens : List Token) (cap : Option Nat) (eq : Option Expr) :
    Except String (Option Nat × Option Expr × List Token) := do
  let ⟨.word "ensures", _⟩ :: rest := tokens | return (cap, eq, tokens)
  let rest ← expect (.word "result") rest
  match rest with
  | ⟨.paired '<' '=', _⟩ :: rest =>
    if cap.isSome then throw "duplicate result upper bound"
    let (n, rest) ← parseNat rest
    unless n < radix do throw "word result bound exceeds 4294967295"
    wordPromises rest (some n) eq
  | ⟨.paired '=' '=', _⟩ :: rest =>
    if eq.isSome then throw "duplicate exact result contract"
    let (e, rest) ← parseArrayExpr rest
    wordPromises rest cap (some e)
  | _ => expected "'<=' or '==' after 'ensures result'" rest

private def parseWordFn (line : Nat) (tokens : List Token) : Except String (WordFn × List Token) := do
  let (name, rest) ← parseName tokens
  let rest ← expect (.symbol '(') rest
  let (params, rest) ← match rest with
    | ⟨.symbol ')', _⟩ :: _ => pure ([], rest)
    | _ => do
      let (first, rest) ← parseArrayParam rest
      parseCommaTail parseArrayParam rest [first]
  let rest ← expect (.symbol ')') rest
  let rest ← expect (.word "returns") rest
  let rest ← expect (.word "word") rest
  let rest ← expect (.word "steps") rest
  let (budget, rest) ← match rest with
    | ⟨.word "infer", _⟩ :: rest => pure (none, rest)
    | _ => do
      let (cap, rest) ← parseNat (← expect (.word "at_most") rest)
      pure (some cap, rest)
  let (resultCap, resultEq, rest) ← wordPromises rest none none
  let rest ← expect (.symbol '{') rest
  let identifiers := bodyNames rest
  let (locals, rest) ← parseLocals rest params []
  let (body, rest) ← parseArrayFnBody rest
  return ({ name, params, budget, body, locals, resultCap, resultEq, source := { line, identifiers } }, rest)

/-- Declarations retain source order within each dependency chain. -/
private partial def parseDeclarations (tokens : List Token) (acc : Preamble) :
    Except String (Preamble × List Token) := do
  match tokens with
  | ⟨.word "fn", line⟩ :: (rest@(_ :: ⟨.symbol '(', _⟩ :: ⟨.word "word", _⟩ :: _))
  | ⟨.word "fn", line⟩ :: (rest@(_ :: ⟨.symbol '(', _⟩ :: ⟨.symbol ')', _⟩ :: _)) =>
    let (fn, rest) ← (parseWordFn line rest).mapError (atLine line "declaration")
    parseDeclarations rest { acc with words := fn :: acc.words }
  | ⟨.word "fn", line⟩ :: rest =>
    let (fn, rest) ← (parseArrayFn rest).mapError (atLine line "declaration")
    parseDeclarations rest { acc with functions := { fn with source.line := line } :: acc.functions }
  | ⟨.word "contract", line⟩ :: rest =>
    let (fn, rest) ← (parseStreamContract rest).mapError (atLine line "declaration")
    parseDeclarations rest { acc with functions := { fn with source.line := line } :: acc.functions }
  | ⟨.word "own", line⟩ :: rest =>
    let (fn, rest) ← (parseOwnFn rest).mapError (atLine line "declaration")
    parseDeclarations rest { acc with owners := { fn with source.line := line } :: acc.owners }
  | ⟨.word "linear", _⟩ :: rest =>
    let (decl, rest) ← parseLinearType rest
    parseDeclarations rest { acc with types := decl :: acc.types }
  | ⟨.word "exits", _⟩ :: rest =>
    let (decl, rest) ← parseLinearType rest
    parseDeclarations rest { acc with types := { decl with publicCases := true } :: acc.types }
  | _ => return ({ acc with
      types := acc.types.reverse
      owners := acc.owners.reverse
      functions := acc.functions.reverse
      words := acc.words.reverse }, tokens)

private partial def parseImports (tokens : List Token) (reversed : List String) :
    Except String (List String × List Token) := do
  match tokens with
  | ⟨.word "use", _⟩ :: rest =>
    let (path, rest) ← parseText rest
    let rest ← expect (.symbol ';') rest
    parseImports rest (path :: reversed)
  | _ => return (reversed.reverse, tokens)

/-- A library may narrow its public surface once, after all imports.
    Pools are closed clients and cannot publish declarations. -/
def parsePreamble (tokens : List Token) (library : Bool := false) :
    Except String (Preamble × List Token) := do
  let (imports, rest) ← parseImports tokens []
  let (exports, rest) ← match rest with
    | ⟨.word "export", line⟩ :: rest => do
      unless library do throw s!"line {line}: 'export' requires a .vlib file"
      let entry := fun ts => parseName ts "an exported type or function name"
      let (first, rest) ← entry rest
      let (names, rest) ← parseCommaTail entry rest [first]
      pure (some (line, names), ← expect (.symbol ';') rest)
    | _ => pure (none, rest)
  let (source, rest) ← parseDeclarations rest ⟨imports, exports, [], [], [], []⟩
  match rest with
  | ⟨.word "use", line⟩ :: _ =>
    throw s!"line {line}: place 'use' before local declarations and exports"
  | ⟨.word "export", line⟩ :: _ =>
    throw s!"line {line}: place one 'export' after imports and before local declarations"
  | _ => return (source, rest)

private partial def parsePoolInputs (tokens : List Token) (reversed : List String) :
    Except String (List String × List Token) := do
  if startsWordArg tokens then return (reversed.reverse, tokens)
  match tokens with
  | ⟨.symbol ',', _⟩ :: ⟨.word name, _⟩ :: rest@(⟨.symbol c, _⟩ :: _) =>
    if c == ',' || c == ')' then parsePoolInputs rest (name :: reversed)
    else return (reversed.reverse, tokens)
  | _ => return (reversed.reverse, tokens)

private def parsePoolArg (tokens : List Token) : Except String (Expr × List Token) :=
  match tokens with
  | ⟨.word "word", line⟩ :: rest =>
    if startsWordArg (⟨.symbol ',', line⟩ :: tokens) then parseExpr rest .pool else parseExpr tokens .pool
  | _ => parseExpr tokens .pool

private def parseSimpleOp (tokens : List Token) : Except String (Op × List Token) := do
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
    let wordAssignment (ctor : String → Expr → Op) (rest : List Token) := do
      let (name, rest) ← parseName rest "a pool word name"
      let rest ← expect (.symbol '=') rest
      let (value, rest) ← parseExpr rest .pool
      return (ctor name value, rest)
    match tokens with
    | ⟨.word "word", _⟩ :: rest => wordAssignment .word rest
    | ⟨.word "set", _⟩ :: rest => wordAssignment .assign rest
    | ⟨.word "draw", _⟩ :: rest => count .draw rest
    | ⟨.word "release", _⟩ :: rest => count .release rest
    | ⟨.word "burn", _⟩ :: rest => count .burn rest
    | ⟨.word "queue", _⟩ :: rest => named .queue rest
    | ⟨.word "array", _⟩ :: rest => named .array rest
    | ⟨.word "push", _⟩ :: rest =>
      let (name, rest) ← parseName rest "a handle name"
      let (value, rest) ← parseExpr rest .pool
      return (.push name value, rest)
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
    | _ => expected "a pool operation or '}'" tokens

mutual
  private partial def parseOp (tokens : List Token) :
      Except String (Op × List OpSite × List Token) := do
    match tokens with
    | ⟨.word "if", _⟩ :: rest =>
      let (test, rest) ← parseExpr rest .pool
      let (yes, yesSites, rest) ← parsePoolBody (← expect (.symbol '{') rest)
      let rest ← expect (.word "else") rest
      let (no, noSites, rest) ← parsePoolBody (← expect (.symbol '{') rest)
      return (.branch test yes no, yesSites ++ noSites, rest)
    | ⟨.word "call", _⟩ :: rest =>
      let (fn, rest) ← parseName rest "an array function name"
      let rest ← expect (.symbol '(') rest
      let (array, rest) ← parseName rest "an array handle name"
      let (inputs, rest) ← parsePoolInputs rest []
      let (args, rest) ← parseCommaTail parsePoolArg rest []
      let rest ← expect (.symbol ')') rest
      let (delivery, success, successSites, rest) ← parsePoolThen rest
      let (fallback, fallbackSites, rest) ← match rest with
        | ⟨.word "else", _⟩ :: rest => do
          let (fallback, fallbackSites, rest) ← parsePoolBody (← expect (.symbol '{') rest)
          pure (some fallback, fallbackSites, rest)
        | _ => pure (none, [], rest)
      let op := Op.apply fn array inputs args delivery success fallback
      return (op, successSites ++ fallbackSites, rest)
    | _ =>
      let (op, rest) ← parseSimpleOp tokens
      return (op, [], rest)

  private partial def parsePoolThen (tokens : List Token) :
      Except String (Delivery × List Op × List OpSite × List Token) := do
    let ⟨.word "then", _⟩ :: rest := tokens | return (.discard, [], [], tokens)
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
      let (success, sites, rest) ← parsePoolBody rest
      return (delivery, success, sites, rest)
    | _ => return (delivery, [], [], rest)

  private partial def parsePoolBody (tokens : List Token) :
      Except String (List Op × List OpSite × List Token) := do
    let (items, rest) ← parseBody "pool" (fun ts => do
      let (op, children, rest) ← parseOp ts
      return ((op, OpSite.node (ts.head?.getD default).line children), ← expect (.symbol ';') rest)) tokens
    let (ops, sites) := items.unzip
    return (ops, sites, rest)
end

def parsePoolDecl (tokens : List Token) : Except String (Pool × List Token) := do
  let (steps, rest) ← parseCapacity "steps" tokens
  let (cells, rest) ← parseCapacity "cells" rest
  let (slots, rest) ← parseCapacity "slots" rest
  let (frames, rest) ← parseCapacity "frames" rest
  let rest ← expect (.symbol '{') rest
  let (⟨imports, _, types, owners, functions, words⟩, rest) ← parsePreamble rest
  let (body, sites, rest) ← parsePoolBody rest
  return ({ steps, cells, slots, frames, body, functions, imports, types, owners, sites, words }, rest)

end V.Parser
