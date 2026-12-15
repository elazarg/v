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
      unless ["--width", "--steps", "--frames", "--cells", "--attempts", "--output-limit", "--replay", "--resume", "--cancel"].contains flag do
        throw s!"unknown pipe option '{flag}'"
      let val :: tail := rest | throw s!"missing value for {flag}"
      flags tail ((flag, val) :: seen)

private def options (args : List String) : Except String Options := do
  let fs ← flags args
  let get := fun (key : String) => (fs.find? (·.1 == key)).map Prod.snd
  let num := fun (key : String) => (get key).mapM fun s =>
    match s.toNat? with
    | some n => Except.ok n
    | none => Except.error s!"{key} expects a natural number"
  let some width ← num "--width" | throw "pipe requires --width N"
  return ⟨width, ← num "--steps", ← num "--frames", ← num "--cells", ← num "--attempts",
    ← num "--output-limit", get "--replay", get "--resume", get "--cancel",
    (get "--meter").isSome, (get "--quote").isSome⟩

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
    let some n := value.toNat? | throw "write expects a positive allowance"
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
  if let .prepare _ := s.phase then return
  if let some bound := opt.attempts then
    if s.meter.attempts ≥ bound then throw s!"pipe exhausted {bound} transport attempts"
  if let .writing p := s.phase then
    if let some bound := opt.outputLimit then
      if s.meter.written + (p.bytes.size - p.cursor) > bound then
        throw s!"pipe write would exceed output limit {bound}"

private def poll (plan : Plan) (l : Limits) (script : Option IO.FS.Handle)
    (input out : IO.FS.Stream) (s : Session) : IO Session := do
  let reply ← respond input script s
  let (next, bytes) ← checked s!"pipe attempt {s.meter.attempts + 1}" (advance plan l s reply)
  if !bytes.isEmpty then
    out.write bytes
    out.flush
  return next

private def counts (m : Meter) : String :=
  s!"read={m.read} written={m.written} rejected={m.rejected} waits={m.waits} attempts={m.attempts} " ++
  s!"needed={m.needed} spent={m.spent} returned={m.returned} resumed={m.resumed} " ++
  s!"cancelled={m.cancelled} held={m.held} peak_held={m.peakHeld} opening={m.funding.need}"

/-- The suspended payload stays with the driver until the last write has
    succeeded. Failures in validation or transport take the cancellation path. -/
private def drive (plan : Plan) (l : Limits) (opt : Options)
    (script : Option IO.FS.Handle) : IO Meter := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  let mut s : Session := {state := plan.start}
  repeat
    match s.phase with
    | .closed => break
    | .resuming => s ← checked "pipe resume" (resume plan l s)
    | _ =>
      let current := s
      let permit := authorize opt current
      try
        checked "pipe" permit
        if let .prepare more := current.phase then
          s ← checked "pipe write" (prepare l current more)
        else
          s ← poll plan l script input out current
      catch err =>
        -- An attempted transport operation costs a poll even on failure.
        -- Refusing a quota or validating a buffer has not polled the host.
        let failed := match permit, current.phase with
          | .ok (), .reading | .ok (), .writing _ =>
            {current with meter := {current.meter with attempts := current.meter.attempts + 1}}
          | _, _ => current
        let m ← if current.phase.suspended then
            checked s!"{err}\npipe cancellation" (cancel plan l failed)
          else pure failed.meter
        if opt.meter then IO.eprintln (counts m)
        throw err
  if let some file := script then
    unless (← file.getLine).isEmpty do throw (IO.userError "replay event after pipe closed")
  return s.meter

def run (path name : String) (args : List String) : IO Unit := do
  let opt ← checked "pipe" (options args)
  unless (System.FilePath.mk path).extension == some "vlib" do
    throw (IO.userError "pipe requires a .vlib file")
  let (_, .pool p) ← Library.load path | throw (IO.userError "pipe requires a library")
  let handler ← checked path (link p name opt.resumeName opt.cancelName)
  unless 0 < opt.width && opt.width ≤ 65535 do throw (IO.userError "pipe width must be in 1..65535")
  let plan ← checked path (estimate handler opt.width)
  let cost := s!"grant={plan.grant} frames={plan.frames} cells={plan.cells}"
  if opt.quoteOnly then
    IO.println cost
    return
  let some steps := opt.steps | throw (IO.userError "pipe requires --steps N or --quote")
  let some depth := opt.frames | throw (IO.userError "pipe requires --frames N or --quote")
  let l : Limits := ⟨opt.width, steps, depth⟩
  checked path (l.gate plan.grant plan.frames)
  if let some limit := opt.cells then
    if plan.cells > limit then throw (IO.userError s!"pipe needs {plan.cells} cells, limit {limit}")
  let m ← match opt.replay with
    | none => drive plan l opt none
    | some file => IO.FS.withFile file .read fun h => drive plan l opt (some h)
  if opt.meter then
    IO.eprintln s!"{cost} {counts m}"

end V.Pipe
