import V.Ingest
import V.Retry
import V.Booking
import V.Codec
import V.Examples
import V.CLI

/-! CLI for the four core programs. Only admitted pools expose data at drop. -/
namespace V.Demo
open CLI

def usage : String := String.intercalate "\n" [
  "v demo booking",
  "v demo log (direct|buffered) CELLS [DRAW]",
  "v demo ingest CELLS [DRAW]",
  "v demo ingest-early CELLS [DRAW]",
  "v demo codec (encode|decode) PREV CSV",
  "v demo guarantee log CELLS",
  "v demo guarantee ingest CELLS",
  "Use '-' for an empty CSV. Supply decimal 32-bit words, up to 4096 per array."]

private def report (u : Usage) (first second : Buffer) : String :=
  s!"grant={u.steps.peak} work={u.steps.net} cells={u.cells.peak} frames={u.frames.peak} " ++
  s!"first={words first} second={words second}"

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
  let x ← parseWord prev
  let b ← parseArray csv
  let p := fn b.data.length
  let (out, actual) := p.run Codec.sem (b, x) 0
  let price := p.quote Codec.price
  -- Report the body price and the entry frame. Dispatch belongs to the caller.
  return report ⟨⟨price.steps.peak, actual.steps.net⟩, actual.cells, actual.invoke.frames⟩ out .empty

private def guarantee (name cells : String) : Except String String := do
  let n ← natural "cell count" cells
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

def dispatch (args : List String) : Except String String := do
  match args with
  | [] | ["--help"] | ["-h"] => return usage
  | ["guarantee", name, cells] => guarantee name cells
  | ["booking"] =>
    pool Booking.pool (fun s => (Booking.client.run Store.sem () s).1) ⟨64, 4, 3⟩
  | "log" :: "direct" :: cells :: draw => log SampleLog.direct cells draw
  | "log" :: "buffered" :: cells :: draw => log SampleLog.buffered cells draw
  | "ingest" :: cells :: draw => ingest false cells draw
  | "ingest-early" :: cells :: draw => ingest true cells draw
  | ["codec", "encode", prev, csv] => codec Codec.encodeProg prev csv
  | ["codec", "decode", prev, csv] => codec Codec.decodeProg prev csv
  | _ => throw usage

end V.Demo
