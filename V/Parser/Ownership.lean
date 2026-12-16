import V.Parser.Expressions

namespace V.Parser

private def parseProofOperand := parseWordOperand (parseName · "a natural number or word parameter name")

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

partial def parseOwnShape (tokens : List Token) (description : String)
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

def parseOwnInput (tokens : List Token) (description : String)
    (leaf : List Token → String → Except String (String × List Token) := fun ts desc => parseName ts desc) :
    Except String (OwnShape × List Token) := do
  let (input, rest) ← parseOwnShape tokens description leaf
  if startsWordArg rest then return (input, rest)
  match rest with
  | ⟨.symbol ',', _⟩ :: (tail@(⟨.word _, _⟩ :: _))
  | ⟨.symbol ',', _⟩ :: (tail@(⟨.symbol '(', _⟩ :: _)) =>
    let (right, rest) ← parseOwnShape tail description leaf
    return (.pair input right, rest)
  | _ => return (input, rest)

/-- A projection prefix ends before the helper or measure name. Consume
    a selector only with its dot, since a name can itself be first or second. -/
private def projectionPrefix : List Token → List Bool × List Token
  | ⟨.word "first", _⟩ :: ⟨.symbol '.', _⟩ :: rest =>
    let (path, tail) := projectionPrefix rest
    (false :: path, tail)
  | ⟨.word "second", _⟩ :: ⟨.symbol '.', _⟩ :: rest =>
    let (path, tail) := projectionPrefix rest
    (true :: path, tail)
  | tokens => ([], tokens)

private def namedPath (labels : Option OwnShape) (name : String) (line : Nat) :
    Except String (List Bool) := do
  let some path := labels.bind (·.route name)
    | throw s!"line {line}: unknown owner label '{name}'"
  return path

private def loanPath (labels : Option OwnShape) (tokens : List Token) :
    Except String (List Bool × List Token) := do
  if let ⟨.word name, line⟩ :: ⟨.symbol '.', _⟩ :: rest := tokens then
    if name != "first" && name != "second" then
      return (← namedPath labels name line, rest)
  return projectionPrefix tokens

private def parseOperands (labels : Option OwnShape) (tokens : List Token) (allowEmpty : Bool) :
    Except String (List Expr × List Token) := do
  let tokens ← expect (.symbol '(') tokens
  if let ⟨.symbol ')', _⟩ :: rest := tokens then
    if allowEmpty then return ([], rest)
    return ← expected "a word expression such as a natural number or word parameter name" tokens
  let (arg, rest) ← parseExpr tokens (.owned labels)
  let (args, rest) ← parseCommaTail (parseExpr · (.owned labels)) rest [arg]
  return (args, ← expect (.symbol ')') rest)

/-- Expand a source statement once its index in the block is known.
    Only ancestor blocks share a word scope, so depth, statement and operand
    indices distinguish all live temporaries. '#' cannot occur in a name. -/
private abbrev OwnStep := Nat → List OwnStmt

private def lowerOperand (depth stmt index : Nat) : Expr → Option OwnStmt × OwnArg
  | .lit n => (none, .lit n)
  | .var name => (none, .var name)
  | expr =>
    let name := s!"#operand.{depth}.{stmt}.{index}"
    (some (.word name expr), .var name)

private def unaryStep (depth : Nat) (expr : Expr) (ctor : OwnArg → OwnStmt) : OwnStep :=
  fun stmt =>
    let (binding, arg) := lowerOperand depth stmt 0 expr
    binding.toList ++ [ctor arg]

/-- Bind in source order on the incoming owner, before even a projected
    borrow enters its focus. Use the ordinary local's bounds and charge. -/
private def operandStep (depth : Nat) (exprs : List Expr) (ctor : List OwnArg → OwnStmt) : OwnStep :=
  fun stmt =>
    let args := exprs.mapIdx (lowerOperand depth stmt)
    args.filterMap Prod.fst ++ [ctor (args.map Prod.snd)]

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

private def parseMeasureClaim (exitTag : Option String) (tokens : List Token)
    (labels : Option OwnShape := none) :
    Except String (MeasureClaim × List Token) := do
  let (target, rest) ← match tokens with
    | ⟨.word "spare", _⟩ :: rest => pure ("spare", rest)
    | _ => do
      let (name, rest) ← parseName (← expect (.word "measure") tokens) "a measure name"
      if name == "spare" then throw "'spare' is reserved for arrays"
      pure (name, rest)
  let (path, rest) ← match labels, rest with
    | some layout, ⟨.word n, _⟩ :: tail =>
      if let some path := layout.route n then pure (path, tail)
      else parseMeasurePath rest (.paired '>' '=')
    | _, _ => parseMeasurePath rest (.paired '>' '=')
  let rest ← expect (.paired '>' '=') rest
  match rest with
  | ⟨.word "input", _⟩ :: ⟨.symbol '.', _⟩ :: rest =>
    let (fields, rest) := projectionPrefix rest
    let (name, rest) ← parseName rest "an input measure name"
    return ({ exitTag, path, target, source := .input fields name }, rest)
  | _ =>
    let (width, rest) ← parseProofOperand rest
    return ({ exitTag, path, target, source := .word width }, rest)

/-- A focus may replace a named slot, even changing its type. Its
    enclosing pair and the sibling are still in place. For deeper paths
    check that no intervening operation can rearrange named components.
    A join keeps the incoming names only when both arms preserve them. -/
private def keepsSlots (shape : OwnShape) : OwnStmt → Bool
  -- A fixed loan preserves the product. A fallible loan produces a
  -- sum, so the checker requires a match before any further projection.
  | .word .. | .checkpoint .. | .borrowInto .. | .borrow .. | .owners .. => true
  | .branch _ yes no | .borrowThen _ _ _ _ yes no =>
    yes.all (fun x => keepsSlots shape x) && no.all (fun x => keepsSlots shape x)
  | .focus side body => match shape with
    | .name _ => false
    | .pair l r =>
      let part := if side then r else l
      match part with
      | .name _ => true
      | .pair .. => body.all (fun x => keepsSlots part x)
  | _ => false
termination_by stmt => sizeOf stmt

private def afterStep (labels : Option OwnShape) : OwnStmt → Option OwnShape
  | .owners _ shape => some shape
  | stmt => labels.filter (keepsSlots · stmt)

mutual
  private partial def parseOwnBody (depth : Nat) (tokens : List Token)
      (labels : Option OwnShape := none) : Except String (List OwnStmt × List OwnSite × List Token) := do
    let (steps, rest) ← collectScopedBody "owned function block" (0, labels) (fun (i, names) ts => do
      let (step, blocks, rest) ← parseOwnStmt depth names ts
      let stmts := step i
      let line := (ts.head?.map Token.line).getD 0
      -- Every generated operand binding belongs to the same source
      -- statement. Only its final instruction has child blocks.
      let count := stmts.length
      let sites := stmts.mapIdx fun j _ =>
        OwnSite.node line (if j + 1 == count then blocks else [])
      return ((stmts, sites), (i + 1, stmts.foldl afterStep names), rest)) tokens []
    let (body, sites) := steps.reverse.unzip
    return (body.flatten, sites.flatten, rest)

  private partial def parseOwnArms (depth : Nat) (tokens : List Token)
      (reversed : List ((String × List OwnStmt) × List OwnSite)) :
      Except String (List (String × List OwnStmt) × List (List OwnSite) × List Token) := do
    match tokens with
    | ⟨.symbol '}', _⟩ :: rest =>
      let (arms, sites) := reversed.reverse.unzip
      return (arms, sites, rest)
    | _ =>
      let (tag, rest) ← parseName tokens "a match arm tag"
      let rest ← expect (.symbol '{') rest
      let (body, sites, rest) ← parseOwnBody depth rest
      parseOwnArms depth rest (((tag, body), sites) :: reversed)

  private partial def parseOwnStmt (depth : Nat) (labels : Option OwnShape) (tokens : List Token) :
      Except String (OwnStep × List (List OwnSite) × List Token) := do
    let simple (stmt : OwnStmt) (rest : List Token) (blocks : List (List OwnSite) := []) :=
      ((fun _ : Nat => [stmt]), blocks, rest)
    let unary (ctor : OwnArg → OwnStmt) (rest : List Token) := do
      let (arg, rest) ← parseExpr rest (.owned labels)
      return (unaryStep depth arg ctor, [], ← expect (.symbol ';') rest)
    let focus (path : List Bool) (rest : List Token) := do
      let side :: inner := path | throw "focus requires a component of a pair"
      let (body, sites, rest) ← parseOwnBody (depth + 1) (← expect (.symbol '{') rest)
      let nested := inner.foldr (fun right block => [OwnStmt.focus right block]) body
      let children := inner.foldr (fun _ block => [OwnSite.node 0 [block]]) sites
      return simple (.focus side nested) rest [children]
    let alternatives (rest : List Token) (success : Option OwnShape) := do
      let (yes, left, rest) ← parseOwnBody (depth + 1) (← expect (.symbol '{') rest) success
      let rest ← expect (.word "else") rest
      let (no, right, rest) ← parseOwnBody (depth + 1) (← expect (.symbol '{') rest) labels
      return (yes, no, [left,right], rest)
    let invocation (description : String) (rest : List Token) := do
      let (fn, rest) ← parseName rest description
      let (args, rest) ← parseOperands labels rest true
      return (fn, args, rest)
    match tokens with
    | ⟨.word "owners", line⟩ :: rest =>
      let (shape, rest) ← parseOwnShape rest "an owner label"
      return simple (.owners line shape) (← expect (.symbol ';') rest)
    | ⟨.word "word", _⟩ :: rest =>
      let (name, rest) ← parseName rest "a local word name"
      let (expr, rest) ← parseExpr (← expect (.symbol '=') rest) (.owned labels)
      return simple (.word name expr) (← expect (.symbol ';') rest)
    | ⟨.word "if", _⟩ :: rest =>
      let (test, rest) ← parseExpr rest (.owned labels)
      let (yes, no, blocks, rest) ← alternatives rest labels
      return simple (.branch test yes no) rest blocks
    | ⟨.word "checkpoint", line⟩ :: rest =>
      let (goal, rest) ← match rest with
        | ⟨.symbol ';', _⟩ :: _ => pure (none, rest)
        | ⟨.word "measure", _⟩ :: _ | ⟨.word "spare", _⟩ :: _ => do
          let (claim, rest) ← parseMeasureClaim none rest labels
          pure (some claim, rest)
        | _ => expected "'spare', 'measure' or ';' after 'checkpoint'" rest
      return simple (.checkpoint line goal) (← expect (.symbol ';') rest)
    | ⟨.word "save", _⟩ :: rest => unary .save rest
    | ⟨.word "take", _⟩ :: rest =>
      let (name, rest) ← parseName rest "a local word name"
      return simple (.take name) (← expect (.symbol ';') rest)
    | ⟨.word "scratch", _⟩ :: rest =>
      let (yes, no, blocks, rest) ← alternatives rest none
      return simple (.scratch yes no) rest blocks
    | ⟨.word "commit", _⟩ :: rest =>
      let (args, rest) ← parseOperands labels rest false
      return (operandStep depth args .commit, [], ← expect (.symbol ';') rest)
    | ⟨.word "start", _⟩ :: rest => return simple .start (← expect (.symbol ';') rest)
    | ⟨.word "advance", _⟩ :: rest =>
      let (item, rest) ← parseName rest "an item name"
      let rest ← expect (.symbol '=') rest
      let (edit, rest) ← parseArrayExpr rest
      return simple (.advance item edit) (← expect (.symbol ';') rest)
    | ⟨.word "reserve", _⟩ :: rest => unary .reserve rest
    | ⟨.word "trim", _⟩ :: rest => do
      let (arg, rest) ← parseExpr rest (.owned labels)
      let (side, rest) ← match rest with
        | ⟨.word "from", _⟩ :: more => match more with
          | ⟨.word "front", _⟩ :: tail => pure (TrimEnd.front, tail)
          | ⟨.word "back", _⟩ :: tail => pure (TrimEnd.back, tail)
          | _ => expected "'front' or 'back'" more
        | _ => pure (TrimEnd.back, rest)
      return (unaryStep depth arg (.trim · side), [], ← expect (.symbol ';') rest)
    | ⟨.word "fill", _⟩ :: rest => unary .fill rest
    | ⟨.word "cancel", _⟩ :: rest => return simple .cancel (← expect (.symbol ';') rest)
    | ⟨.word "wrap", _⟩ :: rest =>
      let (typeName, rest) ← parseOwnTypeName rest "a linear type name"
      let rest ← expect (.symbol '.') rest
      let (tag, rest) ← parseName rest "a linear type case tag"
      return simple (.wrap typeName tag) (← expect (.symbol ';') rest)
    | ⟨.word "match", _⟩ :: rest =>
      let (side, rest) ← match rest with
        | ⟨.word "first", _⟩ :: rest => pure (some false, rest)
        | ⟨.word "second", _⟩ :: rest => pure (some true, rest)
        | ⟨.word name, line⟩ :: rest => do
          match ← namedPath labels name line with
          | [] => pure (none, rest)
          | [side] => pure (some side, rest)
          | _ => throw s!"line {line}: use focus {name} to match a nested owner"
        | _ => pure (none, rest)
      let (arms, blocks, rest) ← parseOwnArms (depth + 1) (← expect (.symbol '{') rest) []
      return simple (.cases side arms) rest blocks
    | ⟨.word "reorder", _⟩ :: rest =>
      let (source, rest) ← parseOwnShape rest "an input owner label"
      let (target, rest) ← parseOwnShape (← expect (.word "to") rest) "an output owner label"
      return simple (.reorder source target) (← expect (.symbol ';') rest)
    | ⟨.word "first", _⟩ :: rest => focus [false] rest
    | ⟨.word "second", _⟩ :: rest => focus [true] rest
    | ⟨.word "focus", line⟩ :: rest =>
      let (name, rest) ← parseName rest "an owner label"
      let path ← namedPath labels name line
      if path.isEmpty then throw s!"line {line}: focus requires a component of a pair"
      focus path rest
    | ⟨.word "call", _⟩ :: rest =>
      let (mode, rest) := match rest with
        | ⟨.word "contract", _⟩ :: (tail@(⟨.word _, _⟩ :: _)) => (CallMode.contract, tail)
        | _ => (CallMode.linked, rest)
      let (fn, args, rest) ← invocation "an owned function name" rest
      return (operandStep depth args (.call mode fn), [], ← expect (.symbol ';') rest)
    | ⟨.word "borrow", _⟩ :: rest =>
      let (path, rest) ← loanPath labels rest
      let (fn, args, rest) ← invocation "an array function name" rest
      match rest with
      | ⟨.word "into", _⟩ :: rest =>
        let (dest, rest) ← parseName rest "a local word name"
        return (operandStep depth args (.borrowInto path fn · dest), [], ← expect (.symbol ';') rest)
      | ⟨.word "then", _⟩ :: rest =>
        let (dest, rest) ← parseName (← expect (.word "word") rest) "a local word name"
        let (yes, no, blocks, rest) ← alternatives rest labels
        let stmt := operandStep depth args (.borrowThen path fn · dest yes no)
        return (stmt, blocks, ← expect (.symbol ';') rest)
      | _ =>
        let stmt := operandStep depth args fun values =>
          path.foldr (fun side body => OwnStmt.focus side [body]) (.borrow fn values)
        return (stmt, [], ← expect (.symbol ';') rest)
    | _ => expected "an owned function statement or '}'" tokens
end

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

def parseLinearType (tokens : List Token) : Except String (LinearType × List Token) := do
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
    | ⟨.word "amortized", line⟩ :: _ =>
      throw s!"line {line}: 'amortized' must be a standalone, unconditional proof clause"
    | ⟨.word "progress", line⟩ :: _ =>
      if hint.guard.isSome then
        throw s!"line {line}: 'progress' cannot have a 'when' guard"
      else
        throw s!"line {line}: 'progress' must be a standalone proof clause"
    | _ => expected "'grant', 'extra_cells', 'frames', 'net_debit', or 'growth'" tokens
  match rest with
  | ⟨.symbol ',', _⟩ :: rest => parseOwnCaps rest hint
  | _ => return (hint, rest)

private def parseOwnHint (tokens : List Token) : Except String (OwnHint × List Token) := do
  match tokens with
  | ⟨.word "when", _⟩ :: rest =>
    let (name, rest) ← parseName rest "a word parameter name"
    let rest ← expect (.paired '=' '=') rest
    let (value, rest) ← parseProofOperand rest
    let hint : OwnHint := { guard := some (name, value) }
    match rest with
    | ⟨.word "infer", _⟩ :: rest => return (hint, rest)
    | _ => parseOwnCaps rest hint
  | ⟨.word "infer", line⟩ :: _ =>
    throw s!"line {line}: 'infer' requires a 'when' guard"
  | _ => parseOwnCaps tokens {}

private structure OwnProof where
  hints : List OwnHint := []
  measures : List MeasureClaim := []
  conditions : List ExitClaim := []
  exitBudgets : List (String × OwnHint) := []
  progress : Option Expr := none
  amortized : Option (Expr × Expr) := none

/-- Read the optional exit prefix once. Measures and budgets allow both
    forms, implications require an exit, and progress and guarded hints stand alone. -/
private def parseClause (tokens : List Token) (proof : OwnProof) :
    Except String (OwnProof × List Token) := do
  let (exitTag, rest) ← match tokens with
    | ⟨.word "on", _⟩ :: rest => do
      let (tag, rest) ← parseName rest "an exit tag"
      pure (some tag, rest)
    | _ => pure (none, tokens)
  match exitTag, rest with
  | _, ⟨.word "amortized", line⟩ :: rest =>
    if exitTag.isSome then
      throw s!"line {line}: 'amortized' cannot have an 'on' exit prefix"
    if proof.amortized.isSome then
      throw s!"line {line}: duplicate 'amortized' proof clause"
    let rest ← expect (.word "steps") rest
    let (paid, rest) ← parseExpr (← expect (.paired '<' '=') rest)
    let rest ← expect (.word "slots") (← expect (.symbol ',') rest)
    let (width, rest) ← parseExpr (← expect (.paired '<' '=') rest)
    return ({ proof with amortized := some (paid, width) }, rest)
  | _, ⟨.word "progress", line⟩ :: rest =>
    if exitTag.isSome then
      throw s!"line {line}: 'progress' cannot have an 'on' exit prefix"
    if proof.progress.isSome then
      throw s!"line {line}: duplicate 'progress' proof clause"
    let (space, rest) ← parseExpr (← expect (.word "with") rest)
    let rest ← expect (.word "free_cells") rest
    if let ⟨.word "when", line⟩ :: _ := rest then
      throw s!"line {line}: 'progress' cannot have a 'when' guard"
    if let ⟨.symbol ',', line⟩ :: _ := rest then
      throw s!"line {line}: 'progress' must be a standalone proof clause"
    return ({ proof with progress := some space }, rest)
  | some exitTag, ⟨.word "implies", _⟩ :: rest =>
    let (param, rest) ← parseName rest "a word parameter"
    let (positive, rest) ← match rest with
      | ⟨.symbol '>', _⟩ :: rest => pure (true, rest)
      | ⟨.paired '=' '=', _⟩ :: rest => pure (false, rest)
      | _ => expected "'> 0' or '== 0'" rest
    let rest ← expect (.number 0) rest
    let claim := { exitTag, param, positive : ExitClaim }
    return ({ proof with conditions := claim :: proof.conditions }, rest)
  | _, ⟨.word "spare", _⟩ :: _
  | _, ⟨.word "measure", _⟩ :: _ =>
    let (claim, rest) ← parseMeasureClaim exitTag rest
    return ({ proof with measures := claim :: proof.measures }, rest)
  | some tag, _ =>
    let (caps, rest) ← parseOwnCaps rest {}
    return ({ proof with exitBudgets := (tag, caps) :: proof.exitBudgets }, rest)
  | none, _ =>
    let (hint, rest) ← parseOwnHint rest
    return ({ proof with hints := hint :: proof.hints }, rest)

private partial def parseOwnProof (tokens : List Token) (proof : OwnProof) :
    Except String (OwnProof × List Token) := do
  if let ⟨.symbol '}', _⟩ :: _ := tokens then
    return ← expected "an owned proof clause" tokens
  let (proof, rest) ← parseClause tokens proof
  let rest ← expect (.symbol ';') rest
  match rest with
  | ⟨.symbol '}', _⟩ :: rest => return (proof, rest)
  | _ => parseOwnProof rest proof

def parseOwnFn (tokens : List Token) : Except String (OwnFn × List Token) := do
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
  let identifiers := bodyNames rest
  let (body, sites, rest) ← parseOwnBody 0 rest
  return ({ name, input, output, params, body, sites, source.identifiers := identifiers, hints := proof.hints.reverse,
            measures := proof.measures.reverse,
            conditions := proof.conditions.reverse,
            exitBudgets := proof.exitBudgets.reverse,
            progress := proof.progress, amortized := proof.amortized }, rest)

end V.Parser
