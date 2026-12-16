import V.Decimal
import V
import V.Experiment
import V.PipeDriver

open V

private def sourceResult (path : String) : Except String α → IO α
  | .ok result => pure result
  | .error message => throw (IO.userError (sourceError path message))

private def readSource (path : String) (process : List Decl × Driver → Except String α) : IO α := do
  sourceResult path (process (← Library.load path))

private def isLibrary (path : String) : Bool :=
  (System.FilePath.mk path).extension == some "vlib"

private def checkDriver (entries : List Entry) : Driver → Except String (List String)
  | .none => .ok []
  | .pool pool => (Pool.check entries pool).map (fun summary => [summary])
  | .terminal terminal => (Terminal.compile entries terminal).map Terminal.describe

private def checked (path : String) (source : List Decl × Driver)
    (settings : Experiment.Settings := []) : Except String (List Entry × List String) := do
  let (decls, driver) := source
  let entries ← check decls
  if isLibrary path then
    unless settings.isEmpty do throw "pool options require a .v client"
    let .pool pool := driver | throw "expected library functions"
    return (entries, (← Borrow.link pool).summaries)
  let driver ← if settings.isEmpty then pure driver else do
    let .pool pool := driver | throw "pool options require a pool declaration"
    pure (Driver.pool (← Experiment.configure pool settings))
  return (entries, ← checkDriver entries driver)

private def checkedLibrary (path : String) : IO Borrow.Table := do
  unless isLibrary path do
    throw (IO.userError s!"{path}: --against requires two .vlib libraries")
  readSource path fun source => do
    let (_, .pool pool) := source | throw "expected a library"
    Borrow.link pool

private def readNat (label value : String) : IO Nat :=
  match decimal? value with
  | some number => pure number
  | none => throw (IO.userError s!"{label} must be a natural number: {value}")

private def run (path name n register fuel : String) (maxFrames : Option String) : IO Unit := do
  let source ← Library.load path
  let (entries, _) ← sourceResult path (checked path source)
  let some entry := lookup entries name | do
    unless ModuleName.isPrivate name do
      if let .pool p := source.2 then
        if p.wordPrices.any (·.1 == name) then
          throw (IO.userError s!"'{name}' is a word function. Use '{name}(...)' in a word expression inside a pool, then run 'v trace FILE.v'.")
        if p.functions.any (·.name == name) || p.owners.any (·.name == name) then
          throw (IO.userError s!"'run' executes register functions. Call '{name}' inside a pool and use 'v trace FILE.v'.")
    throw (IO.userError s!"unknown function: {name}")
  let n ← readNat "N" n
  let register ← readNat "REGISTER" register
  let fuel ← readNat "FUEL" fuel
  let frames ← maxFrames.mapM (readNat "FRAMES")
  let result := match frames with
    | none => entry.code.run n register fuel
    | some capacity => entry.code.runStack n capacity register fuel
  match result with
  | some (result, remaining) =>
    IO.println s!"register = {result}, fuel remaining = {remaining}"
  | none =>
    let error := match frames with
      | none => "insufficient fuel"
      | some capacity =>
        if entry.frames ≤ capacity then "insufficient fuel"
        else if entry.bound.eval n register ≤ fuel then "insufficient frames"
        else "insufficient fuel or frames"
    throw (IO.userError error)

private def readTarget (maxSteps maxFrames : Option String) : IO (Contract × Option Nat) := do
  let contract ← match maxSteps with
    | none => pure Contract.infer
    | some expr =>
      match parseBudget expr with
      | .ok contract => pure contract
      | .error message => throw (IO.userError s!"invalid MAX_STEPS_EXPR: {message}")
  return (contract, ← maxFrames.mapM (readNat "MAX_FRAMES"))

private def printPrice (entry : Sharing.PricedEntry) (mode : String) : IO Unit := do
  let summary := entry.target
  let precision := if summary.precise then "exact" else "at_most"
  IO.println s!"{entry.source.name}(n) target steps {precision} {summary.bound.pretty} frames {summary.frames} ({mode})"

private def printStepBudget : Contract → IO Unit
  | .atMost cost => IO.println s!"target budget at_most {cost.pretty} verified"
  | .atMostCases zero positive =>
    IO.println s!"target budget at_most ifzero({zero.pretty}, {positive.pretty}) verified"
  | _ => pure ()

private def registerBackend (backend : ArrayPricing.Mode) : Backend :=
  { Backend.direct with inlineCalls := backend.inlineCalls }

private def priceRegister (path name : String) (backend : Option ArrayPricing.Mode)
    (decls : List Decl) (driver : Driver)
    (target : Contract) (frames : Option Nat) : IO Unit := do
  if let some backend := backend then
    if backend.allVisits then
      throw (IO.userError s!"backend '{backend.name}' requires an array function")
    let entries ← sourceResult path do
      let entries ← Sharing.checkAndLower (registerBackend backend) decls
      let _ ← checkDriver (entries.map (·.source)) driver
      return entries
    let some entry := entries.find? (·.source.name == name)
      | throw (IO.userError s!"unknown function: {name}")
    -- A named target still reports its inferred price on budget failure.
    printPrice entry backend.name
    if let .error message := Sharing.certifyPrice backend.name entry target frames then
      throw (IO.userError message)
  else
    let choices := (ArrayPricing.Mode.choices.filter (!·.allVisits)).map fun b => (b.name, registerBackend b)
    let result ← sourceResult path <|
      Sharing.search choices decls name target frames
        (fun entries => (checkDriver entries driver).map fun _ => ())
    printPrice result.inferred result.mode

private def printArrayPrice (p : ArrayPricing.Price) : IO Unit :=
  IO.println s!"{p.name}(n) target steps at_most {p.bound.pretty} frames {p.frames} ({p.mode})"

private def validateArraySource (path : String) (decls : List Decl) (pool : Pool) : IO Unit := do
  sourceResult path do
    let entries ← check decls
    unless isLibrary path do
      let _ ← checkDriver entries (.pool pool)

private def inferArray (backend : ArrayPricing.Mode) (pool : Pool) (name : String) :
    Except String ArrayPricing.Price :=
  ArrayPricing.infer pool name backend.inlineCalls backend.allVisits

private def owningBudgetHint (name : String) : String :=
  s!"'{name}' is an owning function. Use 'v check FILE' to see its grant, extra cells and frame bounds."

private def quoteArray (path name mode len capacity : String) (readers : List String) : IO Unit := do
  let some backend := ArrayPricing.Mode.parse mode
    | throw (IO.userError "quote expects direct, inline, direct-all, or inline-all. Use 'v price FILE NAME auto' to select a mode.")
  let (decls, .pool pool) ← Library.load path
    | throw (IO.userError "quote requires a library or pool. Use 'v price FILE NAME MODE' for a register function.")
  validateArraySource path decls pool
  unless ModuleName.isPrivate name || pool.functions.any (·.name == name) do
    let isWord := pool.wordPrices.any (·.1 == name)
    if isWord || pool.owners.any (·.name == name) then
      if isLibrary path then
        discard <| sourceResult path (Borrow.link pool)
      let hint := if isWord then
        s!"'{name}' is a word function. Use 'v price FILE {name} auto' to see its cost."
      else owningBudgetHint name
      throw (IO.userError s!"{path}: quote requires an array function or stream. {hint}")
  let p ← sourceResult path (inferArray backend pool name)
  let d ← readNat "LENGTH" len
  let c ← readNat "CAPACITY" capacity
  let (lengths, rest) := readers.span (· != "--words")
  let sizes ← lengths.mapM (readNat "INPUT_LENGTH")
  let words ← match rest with
    | [] => pure none
    | _ :: args => some <$> args.mapM (readNat "WORD")
  let reserved ← sourceResult path (p.quote d c sizes words)
  IO.println s!"{name} reserved={reserved} frames={p.frames} ceiling={p.bound.eval (d + sizes.sum)} ({p.mode})"

private def priceArray (path name : String) (backend : Option ArrayPricing.Mode)
    (decls : List Decl) (pool : Pool) (target : Contract) (frames : Option Nat) : IO Unit := do
  validateArraySource path decls pool
  let steps ← match target with
    | .infer => pure none
    | .atMost bound => pure (some bound)
    | _ => throw (IO.userError "array pricing requires a polynomial target step budget")
  if let some backend := backend then
    let inferred ← sourceResult path (inferArray backend pool name)
    printArrayPrice inferred
    if let .error message := ArrayPricing.certify inferred steps frames then
      throw (IO.userError message)
  else
    let result ← sourceResult path (ArrayPricing.search pool name steps frames)
    printArrayPrice result.inferred

private def priceWord (path name : String) (source : List Decl × Driver)
    (code : WordCode) (target : Contract) : IO Unit := do
  let _ ← sourceResult path (checked path source)
  let kind := if code.variableCost then "at_most" else "exact"
  IO.println s!"{name} target steps {kind} {code.cost} frames 0 (inline)"
  match target with
  | .infer => pure ()
  | .atMost bound =>
    let cost := Cost.lit code.cost
    unless (cost.proveBound bound).isSome do
      throw (IO.userError s!"target budget failed: {cost.boundFailure bound}")
  | _ => throw (IO.userError "word pricing requires a single step budget")

private def price (path name mode : String) (maxSteps maxFrames : Option String) : IO Unit := do
  let (target, frames) ← readTarget maxSteps maxFrames
  let backend ← if mode == "auto" then pure none else do
    let some backend := ArrayPricing.Mode.parse mode
      | throw (IO.userError s!"backend must be direct, inline, direct-all, inline-all, or auto: {mode}")
    pure (some backend)
  let (decls, driver) ← Library.load path
  match driver with
  | .pool pool =>
    if let some (_, code) := pool.wordPrices.find? (·.1 == name) then
      priceWord path name (decls, driver) code target
    else if pool.functions.any (·.name == name) then
      priceArray path name backend decls pool target frames
    else if decls.any (·.name == name) then
      priceRegister path name backend decls driver target frames
    else
      let _ ← sourceResult path (checked path (decls, driver))
      if !ModuleName.isPrivate name && pool.owners.any (·.name == name) then
        throw (IO.userError s!"{path}: {owningBudgetHint name}")
      throw (IO.userError s!"{path}: unknown function: {name}. Use 'v check FILE' to list available functions.")
  | _ => priceRegister path name backend decls driver target frames
  printStepBudget target
  if let some capacity := frames then
    IO.println s!"target frame budget {capacity} verified"

private def printTurn (out : IO.FS.Stream) (meter : Bool) (s : Terminal.Session t) : IO Unit := do
  for line in s.lines do
    out.putStrLn line
  if meter then
    out.putStrLn s!"meter steps {s.work}/{t.steps} frames {s.frames}/{t.frames}"
  out.flush

private def play (path : String) (meter : Bool) : IO Unit := do
  let checked ← readSource path fun source => do
    let (decls, .terminal terminal) := source | throw "expected a terminal declaration"
    let entries ← check decls
    let ready ← Terminal.compile entries terminal
    return (⟨terminal, ready⟩ : Σ t : Terminal, Terminal.Ready t)
  let input ← IO.getStdin
  let out ← IO.getStdout
  let mut session := Terminal.startSession checked.2
  printTurn out meter session
  while !session.stopped do
    let line ← input.getLine
    if line.isEmpty then
      break
    let command := line.trimAscii.toString
    if command.isEmpty then
      continue
    match Terminal.respond checked.2 session command with
    | .ok next =>
      session := next
      printTurn out meter session
    | .error message => IO.eprintln message

private def describeSign : Sign → String
  | .zero => "zero"
  | .pos => "positive"
  | .unknown => "unknown"

private def readPool (command path : String) : IO (List Entry × Pool) := do
  if isLibrary path then
    throw (IO.userError s!"{command} requires a pool client. Use 'v check FILE.vlib' to inspect the library, or 'v {command} CLIENT.v' on a pool that imports it.")
  readSource path fun source => do
    let (decls, .pool pool) := source | throw "expected a pool declaration"
    return (← check decls, pool)

private def runPool (command path : String) (args : List String) : IO Unit := do
  let settings ← sourceResult path (Experiment.single args)
  let (entries, pool) ← readPool command path
  let pool ← sourceResult path (Experiment.configure pool settings)
  if command == "funding" then
    IO.println (← sourceResult path (Pool.funding entries pool))
  else
    let p := if command == "trace-index" then
      { pool with
        functions := pool.functions.map fun f => { f with traceIndex := true }
        owners := pool.owners.map fun f => { f with traceIndex := true } }
      else pool
    for event in ← sourceResult path (Pool.trace entries p) do
      IO.println event

private def explore (path : String) (args : List String) : IO Unit := do
  let settings ← sourceResult path (Experiment.parse args true)
  let (entries, pool) ← readPool "explore" path
  let mut failures := 0
  for config in settings do
    let p ← sourceResult path (Experiment.configure pool config)
    let label := Experiment.label config
    match Experiment.report entries p with
    | .ok lines => IO.println (label ++ "  " ++ String.intercalate "\n" lines)
    | .error msg =>
      IO.println s!"{label}  rejected  {msg}"
      failures := failures + 1
  if failures > 0 then
    (← IO.getStdout).flush
    throw (IO.userError s!"{path}: {failures} of {settings.length} pool configurations rejected")

private def usage := String.intercalate "\n" [
  "V checks resource budgets and runs programs on an abstract machine.",
  "",
  "  v check FILE                     Check a program or .vlib library and show resource bounds",
  "  v check CANDIDATE.vlib --against REFERENCE.vlib NAME [NAME ...]",
  "                                   Compare owning, word, fixed edit or capped stream contracts",
  "  v check CANDIDATE.vlib --against REFERENCE.vlib --opaque NAME [NAME ...]",
  "                                   Check owning contracts across private representations",
  "  v check WORDS.vlib --against CLIENT.vlib --scan NAME",
  "                                   Relink word calls in the counted scans of NAME",
  "  v trace CLIENT.v                 Run a pool client with the full resource ledger",
  "  v trace-index FILE               Also log indexed array accesses to stderr",
  "  v funding FILE                   Show the minimum opening draw for an admitted pool",
  "  v explore FILE                   Compare work, peak resources and observable results",
  "",
  "Pool options for the commands above: --cells N --draw N --steps N --slots N --frames N",
  "--draw replaces a leading draw. --steps changes the total host budget.",
  "With explore, give one option a comma-separated list to compare runs.",
  "",
  "  v compare LEFT.v RIGHT.v         Compare data at every event of two closed pool runs",
  "  v pipe FILE.vlib NAME --width N (--quote | --steps N --frames N)",
  "      [--replay FILE] [--attempts N] [--output-limit N] [--meter]",
  "      [--cells N] [--resume NAME --cancel NAME]   Handle a suspended More exit",
  "      [--recover NAME --alternate NEW_FILE [--primary-limit N]]",
  "  v play FILE [--meter]            Run a terminal session",
  "  v run FILE NAME N REGISTER FUEL [FRAMES]   Run a register function",
  "  v quote FILE NAME MODE LENGTH CAPACITY [INPUT_LENGTH ...] [--words WORD ...]",
  "                                   Quote an array function or stream at concrete lengths",
  "  v price FILE NAME MODE [MAX_STEPS_EXPR [MAX_FRAMES]]",
  "                                   Price a register, array, stream, or word function",
  "Modes: direct, inline, direct-all, inline-all. Price also accepts auto.",
  "The -all modes apply to arrays and streams. Word functions always use inline.",
  "",
  "Try the sample library and its pool client",
  "  v check examples/library/ingest.vlib",
  "  v explore examples/library/ingest.v --cells 8,9,11"]

private def dispatch : List String → IO Unit
  | ["--help"] | ["-h"] | ["help"] => IO.println usage
  | "check" :: path :: "--against" :: reference :: "--opaque" :: names => do
    let spec ← checkedLibrary reference
    let candidate ← checkedLibrary path
    let lines ← sourceResult s!"{path} against {reference}"
      (Linear.Opaque.compareLibraries spec candidate names)
    for line in lines do IO.println line
  | "check" :: path :: "--against" :: reference :: "--scan" :: rest => do
    let [name] := rest
      | throw (IO.userError "--scan expects one array function name")
    let client ← checkedLibrary reference
    let words ← checkedLibrary path
    IO.println (← sourceResult s!"{path} against {reference}" (Relink.compareClient client words name))
  | "check" :: path :: "--against" :: args => do
    let reference :: names := args
      | throw (IO.userError s!"{path}: --against expects REFERENCE.vlib followed by at least one function name")
    let spec ← checkedLibrary reference
    let candidate ← checkedLibrary path
    for line in ← sourceResult s!"{path} against {reference}" (spec.replacements candidate names) do
      IO.println line
  | "check" :: path :: args => do
    let settings ← sourceResult path (Experiment.single args)
    let (entries, driverLines) ← readSource path fun source => checked path source settings
    for entry in entries do
      let contract := if entry.precise then "exact" else "at_most"
      let spent := match entry.receipt with
        | none => ""
        | some receipt =>
          let zero := receipt.cost.zero.pretty
          let positive := receipt.cost.pos.pretty
          if entry.precise && zero == positive then ""
          else s!" spent ifzero({zero}, {positive})"
      let post := s!"register \{zero -> {describeSign entry.post.zero}, positive -> {describeSign entry.post.pos}}"
      IO.println s!"{entry.name}(n) steps {contract} {entry.bound.pretty} frames {entry.frames}{spent} {post}"
    for line in driverLines do
      IO.println line
  | ["compare", left, right] => do
    let (env, p) ← readPool "compare" left
    let (env', q) ← readPool "compare" right
    let result ← sourceResult s!"{left} vs {right}" (Pool.compareClosed env p env' q)
    IO.println result.report
  | "explore" :: path :: args => explore path args
  | "funding" :: path :: args => runPool "funding" path args
  | "trace" :: path :: args => runPool "trace" path args
  | "trace-index" :: path :: args => runPool "trace-index" path args
  | "pipe" :: path :: name :: args => Pipe.run path name args
  | ["play", path] => play path false
  | ["play", path, "--meter"] => play path true
  | ["run", path, name, n, register, fuel] => run path name n register fuel none
  | ["run", path, name, n, register, fuel, frames] =>
    run path name n register fuel (some frames)
  | "quote" :: path :: name :: mode :: len :: capacity :: readers =>
    quoteArray path name mode len capacity readers
  | ["price", path, name, mode] => price path name mode none none
  | ["price", path, name, mode, maxSteps] => price path name mode (some maxSteps) none
  | ["price", path, name, mode, maxSteps, maxFrames] =>
    price path name mode (some maxSteps) (some maxFrames)
  | _ => throw (IO.userError usage)

def main (args : List String) : IO UInt32 := do
  try
    dispatch args
    return 0
  catch error =>
    -- One-line diagnostics let scripts compare results across source layouts.
    -- Canonical paths identify modules. Render a relative invocation in
    -- the caller's vocabulary, including the follow-on diagnostics.
    let mut text := error.toString
    if let some raw := args[1]? then
      let path := System.FilePath.mk raw
      if path.isRelative && (path.extension == some "vlib" || path.extension == some "v") then
        if let some resolved ← (IO.FS.realPath path).toBaseIO.map Except.toOption then
          text := text.replace (resolved.toString ++ ":") (raw ++ ":")
        text := text.replace ((← IO.currentDir).toString ++ "/") ""
    let short := (← IO.getEnv "V_DIAGNOSTICS") == some "short"
    IO.eprintln (if short then (text.takeWhile (· != '\n')).toString else text)
    return 1
