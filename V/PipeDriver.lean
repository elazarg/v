import V.Decimal
import V.PipeSession
import V.Library

namespace V.Pipe

private structure Options where
  width : Nat
  steps : Option Nat
  frames : Option Nat
  cells : Option Nat
  attempts : Option Nat
  outputLimit : Option Nat
  replay : Option String
  resumeName : Option String
  cancelName : Option String
  recoverName : Option String
  alternate : Option String
  primaryLimit : Option Nat
  meter : Bool
  quoteOnly : Bool

private def flags (args : List String) (seen : List (String × String) := []) :
    Except String (List (String × String)) := do
  match args with
  | [] => return seen
  | flag :: rest =>
    if seen.any (·.1 == flag) then throw s!"duplicate pipe option '{flag}'"
    if ["--meter", "--quote"].contains flag then
      flags rest ((flag, "") :: seen)
    else
      unless ["--width", "--steps", "--frames", "--cells", "--attempts", "--output-limit",
          "--replay", "--resume", "--cancel", "--recover", "--alternate", "--primary-limit"].contains flag do
        throw s!"unknown pipe option '{flag}'"
      let val :: tail := rest | throw s!"missing value for {flag}"
      flags tail ((flag, val) :: seen)

private def options (args : List String) : Except String Options := do
  let fs ← flags args
  let get := fun (key : String) => (fs.find? (·.1 == key)).map Prod.snd
  let num := fun (key : String) => (get key).mapM fun s =>
    match decimal? s with
    | some n => Except.ok n
    | none => Except.error s!"{key} expects a natural number"
  let some width ← num "--width" | throw "pipe requires --width N"
  let quoteOnly := (get "--quote").isSome
  if (get "--recover").isNone then
    if (get "--alternate").isSome || (get "--primary-limit").isSome then
      throw "--alternate and --primary-limit require --recover NAME"
  else if !quoteOnly && (get "--alternate").isNone then
    throw "--recover requires --alternate FILE"
  return ⟨width, ← num "--steps", ← num "--frames", ← num "--cells", ← num "--attempts",
    ← num "--output-limit", get "--replay", get "--resume", get "--cancel",
    get "--recover", get "--alternate", ← num "--primary-limit", (get "--meter").isSome, quoteOnly⟩

private def nibble (c : Char) : Option Nat := do
  if c.isDigit then return c.toNat - '0'.toNat
  let d := c.toLower
  guard ('a' ≤ d && d ≤ 'f')
  return d.toNat - 'a'.toNat + 10

private def parseReply (line : String) : Except String Reply := do
  match line.trimAscii.toString.splitOn " " with
  | ["read", hex] =>
    let [h, l] := hex.toList | throw "read expects two hex digits"
    let some b := (do return 16 * (← nibble h) + (← nibble l) : Option Nat)
      | throw "read expects two hex digits"
    return .byte b.toUInt8
  | ["write", value] =>
    let some n := decimal? value | throw "write expects a positive allowance"
    return .accept n
  | ["end"] => return .eof
  | ["wait"] => return .wait
  | ["error"] => return .failure
  | _ => throw "expected read HH, write N, wait, error or end"

private def checked (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{label}: {e}")

private def respond (input : IO.FS.Stream) (script : Option IO.FS.Handle)
    (s : Session) : IO Reply := do
  if let some file := script then
    let line ← file.getLine
    if line.isEmpty then throw (IO.userError "replay ended before pipe closed")
    return ← checked s!"replay line {s.meter.attempts + 1}" (parseReply line)
  match s.phase with
  | .reading =>
    let chunk ← input.read 1
    if h : 0 < chunk.size then return .byte chunk[0]
    return .eof
  | .writing p => return .accept (p.bytes.size - p.cursor)
  | _ => throw (IO.userError "pipe is not polling")

private def authorize (opt : Options) (s : Session) : Except String Unit := do
  if let .stopped _ := s.phase then throw "transport error, recovery policy stopped the session"
  unless s.phase matches .reading | .writing _ do return
  if let some bound := opt.attempts then
    if s.meter.attempts ≥ bound then throw s!"pipe exhausted {bound} transport attempts"
  if let .writing p := s.phase then
    if let some bound := opt.outputLimit then
      if s.meter.written + (p.bytes.size - p.cursor) > bound then
        throw s!"pipe write would exceed output limit {bound}"

private structure Transport where
  input : IO.FS.Stream
  primary : IO.FS.Stream
  alternate : Option IO.FS.Handle
  primaryLimit : Option Nat
  script : Option IO.FS.Handle

/-- Clip before committing any bytes. A depleted primary has confirmed
    zero progress. An exception inside write or flush has no such guarantee. -/
private def limitReply (t : Transport) (s : Session) (reply : Reply) : Reply :=
  match s.phase, reply, t.primaryLimit with
  | .writing _, .accept n, some cap =>
    if s.alternate || n == 0 then reply
    else
      let left := cap - (s.meter.written - s.meter.alternate)
      if left == 0 then .failure else .accept (min n left)
  | _, _, _ => reply

private def poll (plan : Plan) (l : Limits) (t : Transport) (s : Session) : IO Session := do
  let reply := limitReply t s (← respond t.input t.script s)
  let (next, bytes) ← checked s!"pipe attempt {s.meter.attempts + 1}" (advance plan l s reply)
  if !bytes.isEmpty then
    if s.alternate then
      let some file := t.alternate | throw (IO.userError "missing alternate output")
      file.write bytes
      file.flush
    else
      t.primary.write bytes
      t.primary.flush
  return next

private def counts (m : Meter) : String :=
  s!"read={m.read} written={m.written} rejected={m.rejected} waits={m.waits} attempts={m.attempts} " ++
  s!"needed={m.needed} spent={m.spent} returned={m.returned} resumed={m.resumed} " ++
  s!"cancelled={m.cancelled} held={m.held} peak_held={m.peakHeld} opening={m.funding.need} " ++
  s!"primary={m.written - m.alternate} alternate={m.alternate} " ++
  s!"recoveries={m.recoveries} redirected={m.redirected}"

/-- Only cancel a still-live suspension. A completed cleanup has its own
    receipt even if it returns malformed buffers. -/
private def abort (plan : Plan) (l : Limits) (opt : Options) (s : Session) (err : IO.Error) :
    IO α := do
  let report := fun (m : Meter) => do
    if opt.meter then IO.eprintln (counts m)
  if s.phase.suspended then
    match cancel plan l s with
    | .error msg =>
      report s.meter
      throw (IO.userError s!"{err}\npipe cancellation: {msg}")
    | .ok done =>
      report done.meter
      unless valid l.width done.state && done.meter.held == 0 do
        throw (IO.userError s!"{err}\npipe cancellation: cancellation failed to restore pipe buffers")
  else report s.meter
  throw err

/-- A poll commits its write only after flush. Dispatch commits before
    protocol validation. Neither validation nor resume spends a poll. -/
private def drive (plan : Plan) (l : Limits) (opt : Options)
    (script alternate : Option IO.FS.Handle) : IO Meter := do
  let t : Transport := ⟨← IO.getStdin, ← IO.getStdout, alternate, opt.primaryLimit, script⟩
  let mut s := plan.startSession
  repeat
    let current := s
    if let .closed := current.phase then
      if let some file := script then
        unless (← file.getLine).isEmpty do
          return ← abort plan l opt current (IO.userError "replay event after pipe closed")
      return current.meter
    let permit := authorize opt current
    try
      checked "pipe" permit
      match current.phase with
      | .returned tag => s ← checked s!"pipe after attempt {current.meter.attempts}" (validate l current tag)
      | .resuming => s ← checked "pipe resume" (resume plan l current)
      | .prepare more => s ← checked "pipe write" (prepare l current more)
      | _ => s ← poll plan l t current
    catch err =>
      let failed := match permit, current.phase with
        | .ok (), .reading | .ok (), .writing _ =>
          {current with meter.attempts := current.meter.attempts + 1}
        | _, _ => current
      return ← abort plan l opt failed err

def run (path name : String) (args : List String) : IO Unit := do
  let opt ← checked "pipe" (options args)
  unless (System.FilePath.mk path).extension == some "vlib" do
    throw (IO.userError "pipe requires a .vlib file")
  let (_, .pool p) ← Library.load path | throw (IO.userError "pipe requires a library")
  let handler ← checked path (link p name opt.resumeName opt.cancelName opt.recoverName)
  unless 0 < opt.width && opt.width ≤ 65535 do throw (IO.userError "pipe width must be in 1..65535")
  let plan ← checked path (estimate handler opt.width)
  let cost := s!"grant={plan.grant} frames={plan.frames} cells={plan.totalCells}"
  if opt.quoteOnly then
    IO.println cost
    return
  let some steps := opt.steps | throw (IO.userError "pipe requires --steps N or --quote")
  let some depth := opt.frames | throw (IO.userError "pipe requires --frames N or --quote")
  let l : Limits := ⟨opt.width, steps, depth⟩
  checked path (l.gate plan.grant plan.frames)
  if let some limit := opt.cells then
    if plan.totalCells > limit then throw (IO.userError s!"pipe needs {plan.totalCells} cells, limit {limit}")
  let execute := fun script =>
    match opt.alternate with
    | none => drive plan l opt script none
    | some file => IO.FS.withFile file .writeNew fun h => drive plan l opt script (some h)
  let m ← match opt.replay with
    | none => execute none
    | some file => IO.FS.withFile file .read fun h => execute (some h)
  if opt.meter then
    IO.eprintln s!"{cost} {counts m}"

end V.Pipe
