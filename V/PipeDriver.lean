import V.PipeSession
import V.Library

namespace V.Pipe

private structure Options where
  width : Nat
  steps : Option Nat
  frames : Option Nat
  attempts : Option Nat
  outputLimit : Option Nat
  replay : Option String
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
      unless ["--width", "--steps", "--frames", "--attempts", "--output-limit", "--replay"].contains flag do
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
  return ⟨width, ← num "--steps", ← num "--frames", ← num "--attempts",
    ← num "--output-limit", get "--replay", (get "--meter").isSome, (get "--quote").isSome⟩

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
    (s : Session width) : IO Reply := do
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
  | .closed => throw (IO.userError "pipe already closed")

private def drive (handler : Handler) (l : Limits) (opt : Options)
    (script : Option IO.FS.Handle) : IO Meter := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  let mut s := start l.width
  repeat
    if let .closed := s.phase then break
    if let some bound := opt.attempts then
      if s.meter.attempts ≥ bound then throw (IO.userError s!"pipe exhausted {bound} transport attempts")
    if let .writing p := s.phase then
      if let some bound := opt.outputLimit then
        if s.meter.written + (p.bytes.size - p.cursor) > bound then
          throw (IO.userError s!"pipe write would exceed output limit {bound}")
    let reply ← respond input script s
    let (next, bytes) ← checked s!"pipe attempt {s.meter.attempts + 1}" (advance handler l s reply)
    if !bytes.isEmpty then
      out.write bytes
      out.flush
    s := next
  if let some file := script then
    unless (← file.getLine).isEmpty do throw (IO.userError "replay event after pipe closed")
  return s.meter

def run (path name : String) (args : List String) : IO Unit := do
  let opt ← checked "pipe" (options args)
  unless (System.FilePath.mk path).extension == some "vlib" do
    throw (IO.userError "pipe requires a .vlib file")
  let (_, .pool p) ← Library.load path | throw (IO.userError "pipe requires a library")
  let handler ← checked path (link p name)
  unless 0 < opt.width && opt.width ≤ 65535 do throw (IO.userError "pipe width must be in 1..65535")
  let (grant, frames) := estimate handler opt.width
  let cost := s!"grant={grant} frames={frames} cells={7 + 2 * opt.width}"
  if opt.quoteOnly then
    IO.println cost
    return
  let some steps := opt.steps | throw (IO.userError "pipe requires --steps N or --quote")
  let some depth := opt.frames | throw (IO.userError "pipe requires --frames N or --quote")
  let l : Limits := ⟨opt.width, steps, depth⟩
  checked path (l.gate grant frames)
  let m ← match opt.replay with
    | none => drive handler l opt none
    | some file => IO.FS.withFile file .read fun h => drive handler l opt (some h)
  if opt.meter then
    IO.eprintln s!"{cost} read={m.read} written={m.written} rejected={m.rejected} waits={m.waits} attempts={m.attempts} needed={m.needed} spent={m.spent} returned={m.returned}"

end V.Pipe
