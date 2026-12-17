import V
import V.Demo

open V

-- A checked index needs a live bound even for a hand-built loan.
example : (Loan.Block.seq (.act (.assign "i" (.lit 10)))
    (.act (.load "x" .target (.checked "i")))).indexOK [] = false := by decide

-- The refund exceeds the first gate. An unsigned debit loses this case.
example : (Demand.ofGate 2 5).seq (.ofGate 4 0) = ⟨2, 1⟩ := by decide
example : (Demand.ofGate 10 3).seq (.ofGate 5 0) = ⟨12, 12⟩ := by decide

-- The same request is refused in a small pool and accepted in a larger one.
-- In either case the full copying gate is necessary.
example : (Buffer.ofList [1, 2]).reserveUsage 1 3 =
    ⟨.ofGate 5 3, .zero, .zero⟩ := by decide
example : (Buffer.ofList [1, 2]).reserveUsage 1 4 =
    ⟨.ofGate 5 0, .ofGate 4 2, .zero⟩ := by decide

-- A search that stops before the next change certifies just the prefix.
private def cutoff : Bool :=
  match Verify.sweep (SampleLog.pool SampleLog.buffered) ⟨33, 2, .first [41,52]⟩ 7 0 with
  | .error (.unknown 7) => true
  | _ => false

example : cutoff = true := by decide +kernel

-- The whole interval 7..9 needs one probe, then the tail starts at 10.
private def threshold : Bool :=
  match Verify.sweep (SampleLog.pool SampleLog.buffered) ⟨33, 2, .first [41,52]⟩ 7 1 with
  | .ok 10 => true
  | _ => false

example : threshold = true := by decide +kernel

private def assertProgram (args : List String) (expected : String) : IO Unit :=
  match Demo.dispatch args with
  | .ok r => unless r == expected do
    throw (IO.userError s!"{args} produced {r}, expected {expected}")
  | .error e => throw (IO.userError e)

def main : IO Unit := do
  assertProgram ["codec", "encode", "8", "11,15"]
    "grant=19 work=19 cells=0 frames=1 first=[3,4] second=[]"
  assertProgram ["codec", "decode", "8", "3,4"]
    "grant=15 work=15 cells=0 frames=1 first=[11,15] second=[]"
  assertProgram ["booking"] "grant=34 work=34 cells=4 frames=3 first=[9,8] second=[]"
  for file in ["LibraryLaws", "ProofCases"] do
    let report ← IO.Process.output {cmd := "lean", args := #[s!"examples/{file}.lean"]}
    unless report.exitCode == 0 do
      throw (IO.userError s!"{file} example failed\n{report.stdout}{report.stderr}")
  for file in ["Scalar", "Loan", "Stream", "Meter", "Amounts", "Measures", "Modules", "Replace", "Imports", "Proof"] do
    let result ← IO.Process.output {cmd := "lean", args := #["--run", s!"tests/{file}.lean"]}
    IO.print result.stdout
    IO.eprint result.stderr
    unless result.exitCode == 0 do throw (IO.userError s!"{file} tests failed")
  for file in ["source.py", "contracts.py", "owners.py", "library.py", "insert.py", "stack.py",
      "extents.py", "drain.py", "duet.py", "named.py", "log.py", "pop.py", "graph.py",
      "profile.py", "scalar_review.py", "loan_review.py", "quote_review.py", "review.py", "project_review.py", "laws.py"] do
    let result ← IO.Process.output {cmd := "python3", args := #["-B", s!"tests/{file}"]}
    IO.print result.stdout
    IO.eprint result.stderr
    unless result.exitCode == 0 do throw (IO.userError s!"{file} failed")
