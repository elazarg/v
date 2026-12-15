import RV32.Lower
import RV32.Eval
import RV32.LLVM

open RV32 V

private def buffer (xs : Array Word) : Buffer := ⟨xs, xs.size, Nat.le_refl _⟩

private def unpack : Pipe.Owner → Except String Snapshot
  | ⟨.pair .array .array, x⟩ => return ⟨x.1.data, x.2.data⟩
  | _ => throw "entry did not return the buffer pair"

private def parseWord (s : String) : Except String Word := do
  let some n := s.toNat? | throw s!"expected a decimal word, got '{s}'"
  Borrow.wordLiteral n

/-- One event per line. Optional initial words replace both buffers for
    independent probes. Otherwise the previous event's state is carried. -/
private def compareStep (m : Image) (plan : Pipe.Plan) (previous : Snapshot) (row : String) :
    Except String (Snapshot × String) := do
  let e :: seed ← (row.splitOn " ").mapM parseWord | throw "missing event"
  let x := if seed.isEmpty then previous else ⟨(seed.take 4).toArray, (seed.drop 4).toArray⟩
  let (tag, actual) ← m.step x e
  let input : Pipe.Owner := ⟨.pair .array .array, (buffer x.state, buffer x.output)⟩
  let t ← plan.handler.input.call ⟨m.width, m.grant, m.frames⟩ input #v[e] m.cells
  let (label, out) ← t.exit
  let expected ← unpack out
  unless tag.name == label && expected == actual do
    throw s!"IR disagrees with checked handler on {row}: {tag.name} {repr actual}, expected {label} {repr expected}"
  let fields := [tag.code] ++ (expected.state ++ expected.output).toList.map Fin.val ++ [t.spent]
  return (expected, String.intercalate " " (fields.map toString))

private def check : Except String α → IO α
  | .ok value => pure value
  | .error msg => throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let [path, entry, size, target, cases, grant, depth, cells] := args
    | throw (IO.userError "expected library entry width directory vectors steps frames cells")
  let some width := size.toNat? | throw (IO.userError "invalid width")
  let bundle ← Library.loadBundle path
  let (image, plan) ← check (lower bundle entry width)
  let some steps := grant.toNat? | throw (IO.userError "invalid step limit")
  let some frames := depth.toNat? | throw (IO.userError "invalid frame limit")
  let some budget := cells.toNat? | throw (IO.userError "invalid cell limit")
  let limits : Pipe.Limits := ⟨width, steps, frames⟩
  check (limits.gate plan.grant plan.frames)
  if plan.totalCells > budget then throw (IO.userError s!"pipe needs {plan.totalCells} cells")
  let dir : System.FilePath := target
  let mut x ← check (unpack plan.start)
  let mut receipts := #[]
  for row in (← IO.FS.readFile cases).splitOn "\n" do
    if row.isEmpty then continue
    let (state, receipt) ← check (compareStep image plan x row)
    receipts := receipts.push receipt
    x := state
  IO.FS.writeFile (dir / "expected.txt") (String.intercalate "\n" receipts.toList)
  IO.FS.writeFile (dir / "controller.vir") (reprStr image ++ "\n")
  IO.FS.writeFile (dir / "controller.ll") (← check (LLVM.render image))
  IO.println s!"{entry} grant={plan.grant} frames={plan.frames} cells={plan.cells} compared={receipts.size}"
