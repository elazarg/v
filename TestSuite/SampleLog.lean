import V.SampleLog
import V.Library

namespace TestSuite.SampleLog
open V V.Pool.SampleLog

/-- Compare the owner declarations used in the kernel proof with the
    ones loaded from disk. Canonicalize file paths and source locations. -/
def run : IO Unit := do
  let (_, .pool pool) ← Library.load "examples/library/sample-log-pair.v"
    | throw (IO.userError "expected sample-log pool")
  let direct ← Library.loadBundle "examples/library/sample-log.vlib"
  for (buffered, types, owners) in [(true, pool.types, pool.owners),
      (false, direct.pool.types, direct.pool.owners ++ pool.owners.drop 1)] do
    let normalize (path : String) := if path.isEmpty then "" else "provider"
    let result := types.map fun t => { t with origin := normalize t.origin }
    let locationFree : OwnStmt → OwnStmt
      | .owners _ pattern => .owners 0 pattern
      | stmt => stmt
    let fns := owners.map fun f =>
      { f with origin := normalize f.origin, source := {}, sites := [], body := f.body.map locationFree }
    let model := source buffered
    unless reprStr (result, fns) == reprStr (model.types, model.owners) do
      throw (IO.userError "sample-log source declarations differ from the cleanup proof")

end TestSuite.SampleLog
