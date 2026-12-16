import V.Library
import V.SinkIdentity

namespace TestSuite.SinkIdentity
open V V.Pipe.Redirect

/-- Compare the linked declarations with those in the proof. The physical
    path may change, but both declarations must share a defining module. -/
def run : IO Unit := do
  let bundle ← Library.loadBundle "examples/io/redirect.vlib"
  let some row ← pure (bundle.pool.types.find? (·.name == recovery.name))
    | throw (IO.userError "missing Recovery exit type")
  let some policy ← pure (bundle.pool.owners.find? (·.name == reroute.name))
    | throw (IO.userError "missing reroute policy")
  unless row.origin == policy.origin &&
      reprStr { row with origin := "" } == reprStr recovery &&
      reprStr { policy with origin := "", source := {}, sites := [] } == reprStr reroute do
    throw (IO.userError "recovery policy declarations differ from the sink identity proof")

end TestSuite.SinkIdentity
