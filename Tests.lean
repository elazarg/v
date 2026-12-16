import TestSuite.Core
import TestSuite.FundedBinding
import TestSuite.SampleLog
import TestSuite.SinkIdentity
import Workloads
import Workloads.Ownership
import Workloads.Linear
import Workloads.Flow
import Workloads.Hints
import Workloads.Bounded
import Workloads.Indexed
import Workloads.Descent
import Workloads.Ascent
import Workloads.Heap
import Workloads.Spare
import Workloads.ReportCheck
import TestSuite.Registers
import TestSuite.PoolOps
import TestSuite.ArrayCalls
import TestSuite.ArrayResults
import TestSuite.Streams
import TestSuite.Search
import TestSuite.Terminals
import TestSuite.Parsing
import TestSuite.LinearTypes

def main : IO Unit := do
  TestSuite.Registers.run
  TestSuite.PoolOps.run
  TestSuite.ArrayCalls.run
  TestSuite.ArrayResults.run
  TestSuite.Streams.run
  TestSuite.Search.run
  TestSuite.Terminals.run
  TestSuite.Parsing.run
  TestSuite.Core.run
  TestSuite.LinearTypes.run
  TestSuite.SampleLog.run
  TestSuite.SinkIdentity.run
  Workloads.run
  Workloads.Ownership.run
  Workloads.testLinear
  Workloads.Flow.run
  Workloads.Hints.run
  Workloads.Bounded.run
  Workloads.Indexed.run
  Workloads.Descent.run
  Workloads.Ascent.run
  Workloads.Heap.run
  Workloads.Spare.run
  Workloads.ReportCheck.run
  let cli ← IO.Process.output {cmd := "bash", args := #["tests/cli.sh"]}
  IO.print cli.stdout
  IO.eprint cli.stderr
  unless cli.exitCode == 0 do throw (IO.userError s!"CLI tests exited with {cli.exitCode}")
  IO.println "All V tests passed."
