import V2.Ingest
import V2.Retry
import V2.Booking
import V2.Codec

/-! CLI for the four core programs. Only admitted pools expose data at drop. -/
namespace V2.Demo

def usage : String := String.intercalate "\n" [
  "v2 booking",
  "v2 log (direct|buffered) CELLS [DRAW]",
  "v2 ingest CELLS [DRAW]",
  "v2 ingest-early CELLS [DRAW]",
  "v2 codec (encode|decode) PREV CSV",
  "Use '-' for an empty CSV. Supply decimal 32-bit words, up to 4096 per array."]

def natural (label text : String) (digits : Nat := 20) : Except String Nat := do
  if text.utf8ByteSize > digits then throw s!"{label} exceeds {digits} decimal digits"
  unless text.all Char.isDigit do throw s!"expected a nonnegative decimal {label}"
  let some n := text.toNat? | throw s!"expected a nonnegative decimal {label}"
  return n

private def word (text : String) : Except String (BitVec 32) := do
  let n ← natural "word" text 10
  if n ≥ 2^32 then throw "word must fit in 32 bits"
  return BitVec.ofNat 32 n

def parseArray (text : String) : Except String Buffer := do
  if text == "-" then return .empty
  if text.utf8ByteSize > 11 * 4096 then throw "CSV exceeds the input size limit"
  let parts := text.splitOn ","
  if parts.length > 4096 then throw "CSV exceeds 4096 words"
  return .ofList (← parts.mapM word)

def words (b : Buffer) : String :=
  "[" ++ String.intercalate "," (b.data.map (fun x => toString x.toNat)) ++ "]"

private def report (u : Usage) (first second : Buffer) : String :=
  s!"grant={u.steps.peak} work={u.steps.net} cells={u.cells.peak} frames={u.frames.peak} " ++
  s!"first={words first} second={words second}"

private def deficit (kind : String) (need available : Nat) : String :=
  let unit := if need == 1 then kind else kind ++ "s"
  s!"need {need} {unit}, only {available} available"

def explain (d : Prog.Denied) : String :=
  let n := d.need
  let b := d.available
  if b.steps < n.steps then deficit "step" n.steps b.steps
  else if b.cells < n.cells then deficit "cell" n.cells b.cells
  else deficit "frame" n.frames b.frames

/-- The closed program accounts for setup and cleanup. Replay its pure
prefix to read the two arrays only after all gates have been admitted. -/
private def pool (p : Prog Store.Op Unit Unit) (snapshot : Nat → Buffer × Buffer)
    (b : Budget) : Except String String := do
  let (_, u) ← (p.attempt Store.sem () b).mapError explain
  let (a, c) := snapshot b.cells
  return report u a c

private def budget (cells : String) (draw : List String) (defaultDraw depth : Nat) :
    Except String Budget := do
  let steps ← match draw with
    | [] => pure defaultDraw
    | [n] => natural "draw" n
    | _ => throw usage
  return ⟨steps, ← natural "cell count" cells, depth⟩

private def ingest (early : Bool) (cells : String) (draw : List String) : Except String String := do
  pool (Ingest.program early) (fun s => (Ingest.run s early).1) (← budget cells draw 128 3)

private def log (provider : SampleLog.Provider) (cells : String) (draw : List String) :
    Except String String := do
  pool (SampleLog.pool provider) (fun s => (SampleLog.run provider s).1) (← budget cells draw 200 2)

private def codec (fn : Nat → Prog Codec.Op (Buffer × Codec.Word) Buffer) (prev csv : String) :
    Except String String := do
  let x ← word prev
  let b ← parseArray csv
  let p := fn b.data.length
  let (out, actual) := p.run Codec.sem (b, x) 0
  let price := p.quote Codec.price
  -- Report the body price and the entry frame. Dispatch belongs to the caller.
  return report ⟨⟨price.steps.peak, actual.steps.net⟩, actual.cells, actual.invoke.frames⟩ out .empty

def dispatch (args : List String) : Except String String := do
  match args with
  | ["booking"] =>
    pool Booking.pool (fun s => (Booking.client.run Store.sem () s).1) ⟨64, 4, 3⟩
  | "log" :: "direct" :: cells :: draw => log SampleLog.direct cells draw
  | "log" :: "buffered" :: cells :: draw => log SampleLog.buffered cells draw
  | "ingest" :: cells :: draw => ingest false cells draw
  | "ingest-early" :: cells :: draw => ingest true cells draw
  | ["codec", "encode", prev, csv] => codec Codec.encodeProg prev csv
  | ["codec", "decode", prev, csv] => codec Codec.decodeProg prev csv
  | _ => throw usage

end V2.Demo
