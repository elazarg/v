import V2.Stream.Model
import V2.Loan.ProgramMeter

/-! The same metered pass is used for planning and writing. -/
namespace V2.Stream
open Scalar

private def rate : ProgramMeter.Rate Op
  | _, _, .step a => a.cost
  | _, _, .test _ g => g.cost

private theorem rate_exact : ProgramMeter.Exact sem rate := by
  intro A B op a s
  cases op <;> rfl

def Func.fitsSteps (f : Func) (rs : Readers) (args : List Word) (fuel : Nat) : Bool :=
  (ProgramMeter.run sem rate (f.body.code rs) (f.start rs args) 0 fuel).isSome

theorem Func.fitsSteps_iff (f : Func) (rs args fuel) :
    f.fitsSteps rs args fuel = true ↔ (f.pass rs args).2.steps.peak ≤ fuel :=
  ProgramMeter.fits rate_exact _ _ _ _

end V2.Stream
