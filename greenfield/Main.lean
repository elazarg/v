import V2

open V2

private def usage : String := String.intercalate "\n" [
  "v2 check FILE [STEPS CELLS FRAMES]    infer a sufficient budget across all branches",
  "v2 check FILE --against LIBRARY       check signatures, prices and declared facts",
  "v2 portable FILE [STEPS CELLS FRAMES] cover all conforming procedure providers",
  "v2 relink CLIENT OLD NEW              check a replacement and replay client promises",
  "v2 next FILE HANDLE N                 quote resume and cancel at handle size N",
  "v2 price FILE FN N                    quote a library function at length N",
  "v2 require FILE STEPS FRAMES [FIRST_PREFIX_CSV | --drops CSV ...]",
  "                                      find the least sufficient storage",
  "v2 explore FILE MIN_CELLS             find exact funding across all larger pools",
  "v2 compare LEFT RIGHT MIN_CELLS       compare all dropped arrays across those pools",
  "v2 funding FILE [CELLS]               compute the exact draw for one pool",
  "v2 run FILE [STEPS CELLS FRAMES]      check each gate on one concrete path",
  "v2 trace FILE [STEPS CELLS FRAMES]    show reservations and dropped arrays",
  "v2 verify FILE STEPS MIN_CELLS FRAMES [FIRST_PREFIX_CSV]",
  "v2 verify FILE STEPS MIN_CELLS FRAMES --drops [CSV ...]",
  "                                      check every drop in every larger pool",
  "v2 guarantee log CELLS                check both bundled log programs",
  "v2 guarantee ingest CELLS             check the bundled structural ingest",
  Demo.usage,
  "Proofs, assumptions and limits for these commands are in greenfield/Verification.md."]

private def readBudget : List String → Except String Budget
  | [steps, cells, frames] => do
    return ⟨← Demo.natural "step count" steps, ← Demo.natural "cell count" cells,
      ← Demo.natural "frame count" frames⟩
  | _ => .error usage

private def event : Store.Event → String
  | .ready width => s!"reserve {width} -> ready"
  | .refused width gap => s!"reserve {width} -> refused (short by {gap})"
  | .drop b => s!"drop length={b.data.length} capacity={b.cap} words={Demo.words b}"

private def showDrops (buffers : List Buffer) :=
  "[" ++ String.intercalate "," (buffers.map Demo.words) ++ "]"

private def describeGoal (observation : Verify.Observation) :=
  match observation with
  | .any => ""
  | .exact arrays => s!" drops={showDrops (arrays.map Buffer.ofList)}"
  | .first words => s!" first_prefix={Demo.words (.ofList words)}"

private def explainFailure (b : Budget) (observation : Verify.Observation) (why : Verify.Failure) : String :=
  let claim := describeGoal observation
  match why with
  | .denied cells why => s!"at {cells} cells, {Demo.explain why}"
  | .mismatch cells bs =>
    let got := match observation with
      | .exact _ => "drops=" ++ showDrops bs
      | _ => bs.head?.elim "no drop" (fun buf => s!"first drop {Demo.words buf}")
    s!"at {cells} cells, expected{claim}, observed {got}"
  | .unknown last =>
    s!"inconclusive after checking {b.cells}..{last} cells, each run had a refusal"

private def observe : List String → Except String Verify.Observation
  | [] => pure .any
  | "--drops" :: csv => do return .exact ((← csv.mapM Demo.parseArray).map Buffer.data)
  | [csv] => do return .first (← Demo.parseArray csv).data
  | _ => throw usage

private def certifyGoal (p : Verify.Program) (b : Budget) (obs : Verify.Observation) :
    Except String { _msg : String // ∀ n ≥ b.cells, Verify.Holds p ⟨b.steps,b.frames,obs⟩ n } :=
  match Evaluate.verify p ⟨b.steps,b.frames,obs⟩ b.cells with
  | .ok endpoint =>
    let msg := s!"verified steps={b.steps} cells>={b.cells} frames={b.frames} " ++
      s!"stable_from={endpoint.val}{describeGoal obs}"
    .ok ⟨msg, Verify.sweep_sound endpoint.property⟩
  | .error (.inl msg) => .error msg
  | .error (.inr why) => .error (explainFailure b obs why)

private def checkGoal (p : Verify.Program) (b : Budget) (obs : Verify.Observation) :
    Except String String :=
  (certifyGoal p b obs).map Subtype.val

private def verify (p : Verify.Program) (args : List String) : Except String String := do
  let b ← readBudget (args.take 3)
  let observation ← observe (args.drop 3)
  checkGoal p b observation

private def makeTable (p : Verify.Program) (n : Nat) : Except String (List Profile.Row) := do
  return (← Evaluate.table p n).val

private def storage (p : Verify.Program) (args : List String) : Except String String := do
  let draw :: frames :: target := args | throw usage
  let goal : Verify.Goal := ⟨← Demo.natural "step count" draw, ← Demo.natural "frame count" frames,
    ← observe target⟩
  let rows ← makeTable p 0
  let some n := Profile.required goal rows | do
    let some last := rows.getLast? | throw "empty profile"
    let drops := showDrops (last.outputs.map Buffer.ofList)
    throw (s!"no sufficient minimum storage, cells>={last.start} need draw={last.charge.steps.peak} " ++
      s!"frames={last.charge.frames.peak} and produce drops={drops} when funded")
  return s!"minimum cells={n} for all larger pools steps={goal.steps} frames={goal.frames}" ++
    describeGoal goal.observation

private def evalBlock (mode : String) (block : Static.Block Static.unitSize Static.unitSize)
    (args : List String) :
    Except String String := do
  if mode == "next" then throw "next requires a named resumable type"
  if mode == "check" || mode == "portable" then
    let portable := mode == "portable"
    let u := if portable then block.portableQuote else block.quote
    let cost := s!"steps<={u.steps.peak} cells<={u.cells.peak} frames<={u.frames.peak}"
    if !args.isEmpty then
      let b ← readBudget args
      unless (if portable then block.portableCheck b else block.check b) do
        let reason := if u.steps.peak > b.steps then s!"step limit {b.steps}"
          else if u.cells.peak > b.cells then s!"cell limit {b.cells}"
          else s!"frame limit {b.frames}"
        let which := if portable then "portable" else "static"
        throw s!"{which} estimate exceeds {reason}\n{cost}"
    if portable then return cost ++ "\nportable admission across procedure changes (delivery checked by relink)"
    return cost
  if mode == "funding" then
    let [cells] := args | throw usage
    let n ← Demo.natural "cell count" cells
    let u := (← Evaluate.run block.code () n none Evaluate.allowance).out.2
    if u.cells.peak > n then throw s!"need {u.cells.peak} cells, only {n} available"
    return s!"minimum draw={u.steps.peak} work={u.steps.net} cells={u.cells.peak} frames={u.frames.peak}"
  if mode == "verify" then return ← verify block.code args
  if mode == "require" then return ← storage block.code args
  let b ← readBudget args
  let receipt ← Evaluate.run block.code () b.cells (some b.steps) Evaluate.allowance
  let _ ← (Evaluate.fits receipt b).mapError Demo.explain
  let u := receipt.out.2
  let totals := s!"grant={u.steps.peak} work={u.steps.net} cells={u.cells.peak} frames={u.frames.peak}"

  if mode == "trace" then
    return String.intercalate "\n" (receipt.log.map event ++ [totals])
  return totals

private def describeProc (p : Named.Procedure) : String :=
  s!"proc {p.key} inputs={p.params.length} outputs={p.results.length} {p.bill.describe}" ++
    String.join (p.clauses.map fun c => "\n  ensures " ++ c.describe)

private def withPool {α : Type} (root : Modules.Project)
    (f : Named.Program → Option Named.Claim → Except String α) : Except String α := do
  match Named.parsePool root with
  | .error e => throw e
  | .ok p => f p.block p.claim

private def checkPool {root : Modules.Project} (p : Named.Parsed root) (args : List String) :
    Except String { _msg : String // p.Honors } := do
  match declared : p.claim with
  | none =>
    return ⟨← evalBlock "check" p.block args, by
      intro c h
      rw [declared] at h
      contradiction⟩
  | some c =>
    let proof ← certifyGoal p.block.code c.budget c.goal.observation
    let cost ← evalBlock "check" p.block args
    return ⟨cost ++ "\n" ++ proof.val, by
      intro other h
      cases Option.some.inj (declared.symm.trans h)
      exact proof.property⟩

private def describeNext (root : Modules.Project) (tag : String) (n : Nat) : Except String String := do
  let some k := root.types.entries.lookup tag | throw s!"unknown owner type '{tag}'"
  let mut lines := [s!"{tag} size={n}"]
  for (role, mode) in [("resume", Named.Method.resume), ("cancel", Named.Method.cancel)] do
    let c ← Named.nextContract root.types root.procs (.sealed tag k) mode
    let sig := c.signature
    let b := sig.bill.budget n
    let fields := fun (xs : Named.Fields) =>
      String.intercalate ", " (xs.map fun (key,ty) => s!"{Named.typeName ty} {key}")
    lines := lines ++ [s!"{role} {sig.key}({fields sig.params}) returns ({fields sig.results})",
      s!"  steps<={b.steps} cells<={b.cells} frames<={b.frames} output_size<={n + sig.bill.growth}"]
      ++ sig.clauses.map (fun x => "  ensures " ++ x.describe)
  return String.intercalate "\n" lines

private def namedCommand (mode : String) (root : Modules.Project) (args : List String) :
    Except String String := do
  let lib := root.lib
  let ps := root.procs
  if mode == "next" then
    let [tag, size] := args | throw usage
    return ← describeNext root tag (← Demo.natural "handle size" size)
  if mode == "price" then
    let [fn, size] := args | throw usage
    let n ← Demo.natural "length" size
    if let some p := ps.find? (·.key == fn) then
      let b := p.bill.budget n
      let published := s!"proc {fn} size={n} steps<={b.steps} cells<={b.cells} frames<={b.frames}"
      if p.body.code.weight > 65536 then return published
      let u := p.quote n
      return published ++ "\n" ++
        s!"linked steps<={u.steps.peak} cells<={u.cells.peak} frames<={u.frames.peak}"
    return ← Modules.price lib fn n
  if root.tail.isEmpty then
    if lib.names.isEmpty && ps.isEmpty && root.types.entries.isEmpty then throw "empty library"
    unless mode == "check" && args.isEmpty do throw "expected a pool"
    let procs := ps.reverse.map describeProc
    let types := root.types.entries.reverse.map (fun t => root.types.describe t.1)
    return String.intercalate "\n" (([Modules.describe lib] ++ types ++ procs).filter (!·.isEmpty))
  if mode == "check" then
    match Named.parsePool root with
    | .error e => throw e
    | .ok p => return (← checkPool p args).val
  withPool root fun block checked => do
    let some c := checked | return ← evalBlock mode block args
    let b := c.budget
    if mode == "portable" then
      let limits := if args.isEmpty then [toString b.steps, toString b.cells, toString b.frames] else args
      return ← evalBlock mode block limits
    if !args.isEmpty then return ← evalBlock mode block args
    if mode == "require" then throw "require needs STEPS FRAMES"
    if mode == "funding" then return ← evalBlock mode block [toString b.cells]
    let proof ← checkGoal block.code b c.goal.observation
    if mode == "verify" then return proof
    evalBlock mode block [toString b.steps, toString b.cells, toString b.frames]

private def compareLibraries (new old : Modules.Project) :
    Except String { _msg : String // Named.Compatible new old } := do
  unless new.tail.isEmpty && old.tail.isEmpty do throw "replacement requires libraries without a pool"
  if old.linked.origins.isEmpty then throw "empty reference library"
  for (tag,k) in old.types.entries do
    unless new.types.entries.lookup tag == some k do throw s!"incompatible owner type '{tag}'"
  if types : new.types.covers old.types then
    match words : Modules.against new.lib old.lib with
    | .error e => throw e
    | .ok msg =>
      if procs : Named.conforms new.procs old.procs then
        let parts := [if old.lib.names.isEmpty then "" else msg,
          if old.types.entries.isEmpty then "" else s!"checked {old.types.entries.length} linear types",
          if old.procs.isEmpty then "" else
            s!"checked {old.procs.length} procedure contract{if old.procs.length == 1 then "" else "s"} including dispatch and declared facts " ++
            "(portable admission preserved, concrete budgets and data checked by relink)"]
        return ⟨String.intercalate "\n" (parts.filter (!·.isEmpty)), types, procs, msg, words⟩
      else
        let some missing := old.procs.find? (fun b => !(new.procs.any (·.replaces b))) |
          throw "procedure mismatch"
        if let some candidate := new.procs.find? (·.key == missing.key) then
          for required in missing.clauses do
            unless candidate.clauses.any (·.covers required) do
              throw s!"procedure '{missing.key}' does not preserve ensures {required.describe}"
        throw s!"cannot prove procedure signature and bounds for '{missing.key}'\n{describeProc missing}"
  else
    for (tag,methods) in old.types.resumptions do
      if new.types.resumption tag != some methods then
        throw s!"missing or changed resumption contract for '{tag}'"
    for (tag,_) in old.types.entries do
      for (label,path) in old.types.measures tag do
        unless (new.types.measures tag).lookup label == some path do
          throw s!"missing or changed public measure '{tag}.{label}'"
    throw "incompatible owner measures"

private def against (path ref : String) : IO (Except String String) := do
  let provider ← Modules.graph path
  let reference ← Modules.graph ref
  match provider, reference with
  | .error e, _ | _, .error e => return .error e
  | .ok new, .ok old =>
    match Modules.elaborate new, Modules.elaborate old with
    | .ok impl, .ok spec => return (compareLibraries impl spec).map Subtype.val
    | .error e, _ | _, .error e => return .error e

private def relinkGraphs (files provider : List Modules.SourceFile) (key : System.FilePath) :
    Except String { _msg : String // Named.Relinked files provider key } := do
  match orig : Modules.registry files, supplied : Modules.elaborate provider with
  | .error e, _ | _, .error e => throw e
  | .ok [], _ => throw "empty dependency graph"
  | .ok ((entry,client) :: imports), .ok impl =>
    if entry == key then throw "cannot replace the client itself"
    match found : imports.lookup key with
    | none => throw "reference library is not an import of the client"
    | some spec =>
      unless client.tail.head? == some "pool" do throw "expected a pool client"
      let ok ← compareLibraries impl spec
      match Named.parsePool client with
      | .error e => throw e
      | .ok p =>
        let before ← checkPool p []
        match rebuilt : Modules.registry files (some (key, impl)) with
        | .ok ((path,candidate) :: rest) =>
          if same : entry = path ∧ client.tail = candidate.tail then
            match Named.parsePool candidate with
            | .error e => throw s!"relinked client: {e}"
            | .ok q =>
              let after ← (checkPool q []).mapError (s!"relinked client: {·}")
              return ⟨ok.val ++ "\nrelinked client\n" ++ after.val, entry, client, imports,
                impl, spec, candidate, rest, orig, supplied, found, ok.property,
                by rw [same.1]; exact rebuilt, same.2, p, q,
                p.relink_sound q same.2 before.property after.property⟩
          else throw "relink changed the client pool source"
        | .ok [] => throw "empty dependency graph"
        | .error e => throw e

private def relink (client old new : String) : IO (Except String String) := do
  let key ← try IO.FS.realPath old catch _ => return .error "cannot resolve reference library"
  match ← Modules.graph client, ← Modules.graph new with
  | .error e, _ | _, .error e => return .error e
  | .ok files, .ok provider => return (relinkGraphs files provider key).map Subtype.val

private def withSource {α : Type} (path : String)
    (structural : Named.Program → Except String α) (named : Modules.Project → Except String α) :
    IO (Except String α) := do
  match ← Modules.readText path with
  | .error e => return .error e
  | .ok src =>
    match Scalar.lex src with
    | .ok ("fn" :: _ :: "(" :: arg :: tail) =>
      if ["buffer","pending","saved","unit","("].contains arg || (arg == ")" && tail.head? != some "returns") then
        match Source.check src with
        | .error msg => return .error msg
        | .ok block => return structural block
    | _ => pure ()
    match ← Modules.graph path (some src) with
    | .error e => return .error e
    | .ok files =>
      match Modules.elaborate files with
      | .error e => return .error e
      | .ok root => return named root

private def located (path msg : String) :=
  let base := (System.FilePath.mk path).fileName.getD path
  if msg.startsWith (base ++ ":") then (path.dropEnd base.length).toString ++ msg
  else s!"{path}: {msg}"

private def sourceCommand (mode path : String) (args : List String) :=
  withSource path (evalBlock mode · args) (namedCommand mode · args)

private def profile (path : String) (n : Nat) : IO (Except String (List Profile.Row)) := do
  let generate := fun (p : Named.Program) => makeTable p.code n
  return (← withSource path generate (fun root => withPool root fun p _ => generate p)).mapError
    (located path)

private def uniform (rs : List Profile.Row) :=
  s!"draw={Profile.steps rs} frames={Profile.frames rs}"

private def explore (rows : List Profile.Row) (n : Nat) : String :=
  let header := if Profile.enough rows then s!"minimum for cells>={n} {uniform rows}"
    else s!"no uniform budget for cells>={n}"
  -- A reservation may change the path while the same earlier allocation
  -- still rules out admission. Keep the proof rows intact and merge only
  -- adjacent denials with an identical required peak for display.
  let spans := rows.foldl (init := ([] : List (Nat × Option Nat × String))) fun acc r =>
    let stop := r.gap.map (fun g => r.start + g - 1)
    let u := r.charge
    let peak := u.cells.peak
    let acc := if r.start ≥ peak then acc else
      let deny := s!"need {peak} cells"
      let hi := some (min (peak - 1) (stop.getD (peak - 1)))
      match acc with
      | (lo, some last, msg) :: rest =>
        if last + 1 == r.start && msg == deny then (lo, hi, deny) :: rest
        else (r.start, hi, deny) :: acc
      | _ => (r.start, hi, deny) :: acc
    if stop.any (· < peak) then acc else
      let ok := s!"draw={u.steps.peak} work={u.steps.net} peak={peak} " ++
        s!"frames={u.frames.peak} drops={showDrops (r.outputs.map Buffer.ofList)}"
      (max r.start peak, stop, ok) :: acc
  let lines := spans.reverse.map fun (lo, stop, msg) =>
    s!"cells={lo}..{(stop.map toString).getD "inf"} {msg}"
  String.intercalate "\n" (header :: lines)

private def comparePrograms (left right : List Profile.Row) (n : Nat) : Except String String := do
  unless Profile.enough left do throw s!"left program lacks storage for some cells>={n}"
  unless Profile.enough right do throw s!"right program lacks storage for some cells>={n}"
  if let (a,b) :: _ := Profile.conflicts left right then
    throw (s!"at {max a.start b.start} cells, left drops={showDrops (a.outputs.map Buffer.ofList)} " ++
      s!"right drops={showDrops (b.outputs.map Buffer.ofList)}")
  return s!"same drops for cells>={n}\nleft minimum {uniform left}\nright minimum {uniform right}"

private def profiles (left : String) (right : Option String) (cells : String) :
    IO (Except String String) := do
  match Demo.natural "cell count" cells with
  | .error e => return .error e
  | .ok n =>
    match ← profile left n with
    | .error e => return .error e
    | .ok rows =>
      let some path := right | return .ok (explore rows n)
      return (← profile path n).bind (comparePrograms rows · n)

private def guarantee (name cells : String) : Except String String := do
  let n ← Demo.natural "cell count" cells
  match name with
  | "log" =>
    if n < 5 then throw "the common contract requires at least 5 cells including setup"
    let _ ← Examples.log n
    let copies := String.intercalate "," ((SampleLog.copies n).map toString)
    return s!"sufficient draw={SampleLog.allowance n} cells={n} frames=2\n" ++
      s!"copies of 52 before cleanup belong to [{copies}]"
  | "ingest" =>
    if n < 7 then throw "setup requires at least 7 cells"
    let r ← Examples.reading n
    let result := if r.val.2 then "delivered" else "still pending"
    return s!"minimum draw={r.val.1} cells={n} frames=3\nsample 31 is {result}"
  | _ => throw usage

private def command (args : List String) : IO (Except String String) := do
  match args with
  | ["--help"] | ["-h"] => return .ok usage
  | ["check", path, "--against", ref] => return ← against path ref
  | ["explore", path, cells] => return ← profiles path none cells
  | ["compare", a, b, cells] => return ← profiles a (some b) cells
  | ["relink", client, old, new] => return ← relink client old new
  | ["booking"] => return Demo.dispatch args
  | ["guarantee", name, cells] => return guarantee name cells
  | op :: path :: more =>
    if op == "check" || op == "portable" || op == "run" || op == "trace" || op == "verify" || op == "require" || op == "price" || op == "next" || op == "funding" then
      try
        return (← sourceCommand op path more).mapError (located path)
      catch e => return .error (toString e)
    return (Demo.dispatch args).mapError fun e => if e == Demo.usage then usage else e
  | _ => return .error usage

def main (args : List String) : IO UInt32 := do
  match ← command args with
  | .ok msg => IO.println msg; return 0
  | .error msg =>
    if msg.endsWith usage && !args.isEmpty then
      let key := "v2 " ++ args.headD "" ++ " "
      let hint := ((usage.splitOn "\n").find? (·.startsWith key)).getD "see v2 --help"
      IO.eprintln ((msg.dropEnd usage.length).toString ++ hint)
    else IO.eprintln msg
    return 1
