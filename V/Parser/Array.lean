import V.Parser.Expressions
import V.Parser.Cost

namespace V.Parser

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

private def parseCallStmt (make : String → String → List Expr → Option String → α)
    (tokens : List Token) : Except String (α × List Token) := do
  let (fn, array, args, rest) ← parseArrayCall tokens
  let (dest, rest) ← parseCallDestination rest
  return (make fn array args dest, ← expect (.symbol ';') rest)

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
  | ⟨.word "call", _⟩ :: rest => parseCallStmt IndexStmt.call rest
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
  match finalCall, tokens with
  | _, ⟨.symbol '}', _⟩ :: _ => return (reversed.reverse, tokens)
  -- Only a slice argument marks the final call in a shrinking prefix loop.
  | true, ⟨.word "call", _⟩ :: _ :: ⟨.symbol '(', _⟩ :: _ :: ⟨.symbol '[', _⟩ :: _ =>
    return (reversed.reverse, tokens)
  | _, _ =>
    let (stmt, rest) ← parseIndexStmt tokens
    parseIndexBody rest (stmt :: reversed) finalCall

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

private def parseRange (tokens : List Token) :
    Except String (String × Nat × List Token) := do
  let (array, rest) ← parseArrayLength (← parseRangeStart 0 tokens)
  let (divisor, rest) ← match rest with
    | ⟨.symbol '/', _⟩ :: rest => parseNat rest
    | _ => pure (1, rest)
  return (array, divisor, rest)

private def parseVisitLimit (tokens : List Token) : Except String (RepeatBound × List Token) := do
  match tokens with
  | ⟨.number n, _⟩ :: rest => return (.fixed n, rest)
  | ⟨.word "len", _⟩ :: _ =>
    let (name, rest) ← parseArrayLength tokens
    return (.length name, rest)
  | ⟨.word "bits", _⟩ :: rest =>
    let (name, rest) ← parseArrayLength (← expect (.symbol '(') rest)
    return (.bits name, ← expect (.symbol ')') rest)
  | _ => expected "a literal, len(array) or bits(len(array))" tokens

private def parseRepeatBound (tokens : List Token) : Except String (RepeatBound × List Token) := do
  let (limit, rest) ← parseVisitLimit tokens
  let ⟨.word "prove", _⟩ :: rest := rest | return (limit, rest)
  let rest ← expect (.symbol '{') rest
  let rest ← expect (.word "amortize") rest
  let (cursor, rest) ← parseWordRef rest
  let rest ← expect (.word "by") rest
  let (stride, rest) ← parseNat rest "a positive word stride"
  let rest ← expect (.symbol ';') rest
  return (.amortized limit cursor stride, ← expect (.symbol '}') rest)

private structure PathParser (P N : Type) where
  probe : List Token → Except String (P × List Token)
  next : List Token → Except String (N × List Token)

private def parseWordProbe (tokens : List Token) : Except String ((Expr × String) × List Token) := do
  let (offset, rest) ← parseArrayExpr tokens
  let rest ← expect (.word "in") rest
  let (array, rest) ← parseName rest "an array parameter name"
  return ((offset, array), rest)

mutual
  private partial def parsePathBlock (syntaxFor : PathParser P N) (tokens : List Token) :
      Except String (PathStmt P N × List Token) := do
    let rest ← expect (.symbol '{') tokens
    let (body, rest) ← parsePathBody syntaxFor rest
    return (body, ← expect (.symbol '}') rest)

  private partial def parsePathArms (syntaxFor : PathParser P N) (tokens : List Token) :
      Except String (PathStmt P N × PathStmt P N × List Token) := do
    let (yes, rest) ← parsePathBlock syntaxFor tokens
    if let ⟨.word "else", _⟩ :: rest := rest then
      let (no, rest) ← parsePathBlock syntaxFor rest
      return (yes, no, rest)
    return (yes, .done, rest)

  private partial def parsePathBody (syntaxFor : PathParser P N) (tokens : List Token) :
      Except String (PathStmt P N × List Token) := do
    match tokens with
    | ⟨.symbol '}', _⟩ :: _ => return (.done, tokens)
    | ⟨.word "if", _⟩ :: ⟨.word "index", _⟩ :: ⟨.word name, _⟩ :: rest =>
      let rest ← expect (.symbol '=') rest
      let (index, rest) ← syntaxFor.probe rest
      let (yes, no, rest) ← parsePathArms syntaxFor rest
      let (tail, rest) ← parsePathBody syntaxFor rest
      return (.probe name index yes no tail, rest)
    | ⟨.word "if", _⟩ :: rest =>
      let (test, rest) ← parseArrayExpr rest
      let (yes, no, rest) ← parsePathArms syntaxFor rest
      let (tail, rest) ← parsePathBody syntaxFor rest
      return (.branch test yes no tail, rest)
    | ⟨.word "for", _⟩ :: ⟨.word cursor, _⟩ :: ⟨.word "in", _⟩ :: rest =>
      let (array, divisor, rest) ← parseRange rest
      let (body, rest) ← parsePathBlock syntaxFor rest
      let (tail, rest) ← parsePathBody syntaxFor rest
      return (.nested (.counted cursor array divisor) body tail, rest)
    | ⟨.word "repeat", _⟩ :: rest =>
      let (limit, rest) ← parseRepeatBound rest
      let (body, rest) ← parsePathBlock syntaxFor rest
      let (tail, rest) ← parsePathBody syntaxFor rest
      return (.nested limit body tail, rest)
    | ⟨.word "next", _⟩ :: rest =>
      let (name, rest) ← syntaxFor.next rest
      return (.next name, ← expect (.symbol ';') rest)
    | ⟨.word "break", _⟩ :: rest => return (.stop, ← expect (.symbol ';') rest)
    | _ =>
      let (op, rest) ← parseIndexStmt tokens
        "an indexed operation, 'if' or '}'"
      let (body, rest) ← parsePathBody syntaxFor rest
      return (.step op body, rest)
end

/-- Preserve the straight-line specialization for its exact grouped
    address proof, per-word price and relinking certificate. Every other
    body keeps its ordinary path representation, including fixed calls. -/
private def straight : RepeatStmt → Option (List IndexStmt)
  | .done => some []
  | .step (.call ..) _ => none
  | .step op rest => (straight rest).map (op :: ·)
  | _ => none

private def visitParser : PathParser (Expr × String) Unit :=
  ⟨parseWordProbe, fun ts => .ok ((), ts)⟩

private def parseIndexLoop (cursor : String) (tokens : List Token) :
    Except String (ArrayStmt × List Token) := do
  let (array, divisor, rest) ← parseRange tokens
  let (body, rest) ← parsePathBlock visitParser rest
  if let some ops := straight body then return (.indexed cursor array divisor ops, rest)
  return (.bounded (.counted cursor array divisor) body, rest)

private def parseWalk (up : Bool) (tokens : List Token) : Except String (ArrayStmt × List Token) := do
  let (cursor, rest) ← parseName tokens "a traversal cursor name"
  let rest ← expect (.word "in") rest
  let (array, rest) ← parseName rest "an array parameter name"
  let (body, rest) ← parsePathBlock ⟨parseIndexExpr, (parseName · "an index name")⟩ rest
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
  partial def parseArrayFnBody (tokens : List Token) :
      Except String (List ArrayStmt × List Token) :=
    parseBody "array function block" parseArrayStmt tokens

  private partial def parseArrayStmt (tokens : List Token) :
      Except String (ArrayStmt × List Token) := do
    match tokens with
    | ⟨.word "if", _⟩ :: ⟨.word "index", _⟩ :: ⟨.word cursor, _⟩ :: rest =>
      let rest ← expect (.symbol '=') rest
      let ((offset, array), rest) ← parseWordProbe rest
      let (hit, miss, rest) ← parsePathArms visitParser rest
      return (.atIndex cursor array offset hit miss, rest)
    | ⟨.word "if", _⟩ :: ⟨.word "len", _⟩ :: ⟨.symbol '(', _⟩ :: rest =>
      let (array, rest) ← parseName rest "an array parameter name"
      let rest ← expect (.symbol ')') rest
      let rest ← (expect (.symbol '<') rest).mapError fun _ =>
        "array length guards require 'if len(destination) < limit' in a batch, use a word count for other tests"
      let (limit, rest) ← parseName rest "a word parameter name"
      let rest ← expect (.symbol '{') rest
      let (below, rest) ← parseArrayFnBody rest
      let rest ← expect (.word "else") rest
      let rest ← expect (.symbol '{') rest
      let (full, rest) ← parseArrayFnBody rest
      return (.ifLength array limit below full, rest)
    | ⟨.word "if", _⟩ :: rest =>
      let (test, rest) ← parseArrayExpr rest
      let (yes, rest) ← parseArrayFnBody (← expect (.symbol '{') rest)
      let (no, rest) ← match rest with
        | ⟨.word "else", _⟩ :: rest => parseArrayFnBody (← expect (.symbol '{') rest)
        | _ => pure ([], rest)
      -- Preserve the one-tick immediate guards used for entry pricing and streams.
      match test, yes, no with
      | .compare .ne (.var x) (.lit n), [], [.ret result]
      | .compare .eq (.var x) (.lit n), [.ret result], [] =>
        return (.guardEq x n result, rest)
      | .compare .ne (.var x) (.lit n), [], [.emit a value none]
      | .compare .eq (.var x) (.lit n), [.emit a value none], [] =>
        return (.emit a value (some (x, n)), rest)
      | _, _, _ => return (.branch test yes no, rest)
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
    | ⟨.word "repeat", _⟩ :: rest => do
      let (limit, rest) ← parseRepeatBound rest
      let (body, rest) ← parsePathBlock visitParser rest
      return (.bounded limit body, rest)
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
        let (body, rest) ← parseArrayFnBody rest
        return (.drain item array y right predicate chosen body, rest)
      | _ =>
        let (limit, rest) ← match rest with
          | ⟨.word "limit", _⟩ :: tail => do
            let (arg, tail) ← parseWordOperand parseWordRef tail
            pure (some arg, tail)
          | _ => pure (none, rest)
        let rest ← expect (.symbol '{') rest
        let (body, rest) ← parseArrayFnBody rest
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
      let (word, rest) ← parseArrayExpr rest
      return (.push array word, ← expect (.symbol ';') rest)
    | ⟨.word "set", _⟩ :: rest =>
      let (name, value, rest) ← parseWordAssignment rest
      return (.set name value, rest)
    | ⟨.word "call", _⟩ :: rest => parseCallStmt ArrayStmt.call rest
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

partial def parseLocals (tokens : List Token) (names : List String)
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

/-- Calls in nested paths share the declaration's helper scope. The
    closing brace of the outer body ends the index. -/
private def callSites (tokens : List Token) : List (String × Nat) := Id.run do
  let mut depth := 0
  let mut call := none
  let mut sites := []
  for token in tokens do
    if let some line := call then
      if let .word name := token.lexeme then sites := (name, line) :: sites
    call := none
    match token.lexeme with
    | .word "call" => call := some token.line
    | .symbol '{' => depth := depth + 1
    | .symbol '}' => if depth == 0 then break else depth := depth - 1
    | _ => pure ()
  return sites.reverse

def parseArrayFn (tokens : List Token) : Except String (ArrayFn × List Token) := do
  let (fn, rest) ← parseArrayFnHead tokens
  let (budget, rest) ← parseArrayBudget rest
  let rest ← expect (.symbol '{') rest
  let identifiers := bodyNames rest
  let (locals, rest) ← parseLocals rest (fn.array :: fn.inputs ++ fn.params) []
  let calls := callSites rest
  let (body, rest) ← parseArrayFnBody rest
  return ({ fn with budget, body, locals, source.calls := calls, source.identifiers := identifiers }, rest)

def parseStreamContract (tokens : List Token) : Except String (ArrayFn × List Token) := do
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

end V.Parser
