import V2.Loan.Program
import V2.Loan.ProgramMeter

/-! Bounded evaluation of a loan after its argument charge. -/
namespace V2.Loan
open Scalar

private def rate : ProgramMeter.Rate (Op len) := fun op => (price op).steps.peak

private theorem rate_exact : ProgramMeter.Exact (sem (len := len)) rate := by
  intro A B op a s
  cases op <;> rfl

def Func.fitsSteps (f : Func) (buf : List Word) (readers : List (List Word))
    (args : List Word) (fuel : Nat) : Bool :=
  (ProgramMeter.run sem rate (f.body.compile buf.length (limit buf readers))
    (f.initial buf readers args) 0 fuel).isSome

theorem Func.fitsSteps_iff (f : Func) (buf readers args fuel) :
    f.fitsSteps buf readers args fuel = true ↔
      (f.execute buf readers args).2.steps.peak ≤ fuel :=
  ProgramMeter.fits rate_exact _ _ _ _

end V2.Loan
