import V.Parser.Register
import V.Parser.Terminal
import V.Parser.Pool
import V.DeclarationDiagnostics

namespace V
open Parser

private partial def parseTopLevel (tokens : List Token) (reversed : List Decl) :
    Except String (List Decl × Driver) := do
  match tokens with
  | ⟨.word "use", line⟩ :: _ =>
    throw s!"line {line}: put 'use' inside the pool before declarations, or at the top of a .vlib file"
  | ⟨.word "fn", line⟩ :: _ :: ⟨.symbol '(', _⟩ :: ⟨.word "mut", _⟩ :: _
  | ⟨.word "fn", line⟩ :: _ :: ⟨.symbol '(', _⟩ :: ⟨.word "word", _⟩ :: _
  | ⟨.word "fn", line⟩ :: _ :: ⟨.symbol '(', _⟩ :: ⟨.symbol ')', _⟩ :: _
  | ⟨.word "own", line⟩ :: ⟨.word "fn", _⟩ :: _
  | ⟨.word "contract", line⟩ :: ⟨.word "fn", _⟩ :: _
  | ⟨.word "linear", line⟩ :: _ | ⟨.word "exits", line⟩ :: _ =>
    throw s!"line {line}: put library declarations inside a pool or save them in a .vlib file"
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
  let tokens ← tokenize src.toSlice 1 []
  let (decls, driver) ← parseTopLevel tokens []
  if let .pool p := driver then
    if p.imports.isEmpty then
      return (decls, .pool (← WordEnv.bindPool {} p
        (onFailure := independentErrors p.types p.functions p.owners)))
  return (decls, driver)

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

/-- Read the library surface as well as its implementation. -/
def parseModuleSource (src : String) : Except String Preamble := do
  let tokens ← tokenize src.toSlice 1 []
  let (source, rest) ← parsePreamble tokens true
  let _ ← expect .eof rest
  return source

/-- Inspect all declarations, including private definitions. Linking
    uses parseModuleSource to retain the export list. -/
def parseModule (src : String) :
    Except String (List String × List LinearType × List OwnFn × List ArrayFn × List WordFn) := do
  let m ← parseModuleSource src
  return (m.imports, m.types, m.owners, m.functions, m.words)

/-- Parse a library's imports and array functions without a pool wrapper. -/
def parseLibrary (src : String) : Except String (List String × List ArrayFn) := do
  let (imports, [], [], functions, []) ← parseModule src
    | throw "expected only array functions"
  return (imports, functions)

/-- Parse a terminal and its preceding function declarations. -/
def parseTerminal (src : String) : Except String (List Decl × Terminal) := do
  let (decls, .terminal terminal) ← parseFile src
    | .error "expected a terminal declaration"
  return (decls, terminal)

/-- Parse one complete cost expression, without a contract keyword. -/
def parseCostExpr (src : String) : Except String Cost := do
  let tokens ← tokenize src.toSlice 1 []
  let (cost, rest) ← parseCost tokens
  let _ ← expect .eof rest
  return cost

/-- Parse a scalar or entry-dependent cost as an upper-bound contract. -/
def parseBudget (src : String) : Except String Contract := do
  let tokens ← tokenize src.toSlice 1 []
  let (contract, rest) ← parseContractCost .atMost .atMostCases tokens
  let _ ← expect .eof rest
  return contract

end V
