import V.Admission
import V.Buffer

/-! Shared parsing and formatting for the command line. -/
namespace V.CLI

def natural (label text : String) (digits : Nat := 20) : Except String Nat := do
  if text.utf8ByteSize > digits then throw s!"{label} exceeds {digits} decimal digits"
  unless text.all Char.isDigit do throw s!"expected a nonnegative decimal {label}"
  let some n := text.toNat? | throw s!"expected a nonnegative decimal {label}"
  return n

def parseWord (text : String) : Except String (BitVec 32) := do
  let n ← natural "word" text 10
  if n ≥ 2^32 then throw "word must fit in 32 bits"
  return BitVec.ofNat 32 n

def parseArray (text : String) : Except String Buffer := do
  if text == "-" then return .empty
  if text.utf8ByteSize > 11 * 4096 then throw "CSV exceeds the input size limit"
  let parts := text.splitOn ","
  if parts.length > 4096 then throw "CSV exceeds 4096 words"
  return .ofList (← parts.mapM parseWord)

def words (b : Buffer) : String :=
  "[" ++ String.intercalate "," (b.data.map (fun x => toString x.toNat)) ++ "]"

private def deficit (kind : String) (need available : Nat) : String :=
  let unit := if need == 1 then kind else kind ++ "s"
  s!"need {need} {unit}, only {available} available"

def explain (d : Prog.Denied) : String :=
  let n := d.need
  let b := d.available
  if b.steps < n.steps then deficit "step" n.steps b.steps
  else if b.cells < n.cells then deficit "cell" n.cells b.cells
  else deficit "frame" n.frames b.frames

end V.CLI
