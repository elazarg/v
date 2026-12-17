import V.Refinement
import Lean.Elab.Tactic.Decide

/-! Helpers for proof files that identify the code elaborated from a
closed source file. The proof term is reflexivity. As in `decide +kernel`,
the kernel checks the closed equality without the elaborator's reduction
heuristics. This also works for typed programs containing functions. -/
namespace V.Library
open Lean Meta Elab Tactic in
elab "kernel_rfl" : tactic => do
  closeMainGoalUsing `kernel_rfl fun ty _ => do
    let ty ← instantiateMVars ty
    let some (_, _, rhs) := ty.eq? | throwError "expected a closed program equality"
    let pf ← mkEqRefl rhs
    let lemmaName ← withOptions (Elab.async.set · false) do mkAuxLemma [] ty pf
    return mkConst lemmaName

def checked {α : Type 1} (x : Except String α) (ok : x.isOk = true) : α := by
  cases x with
  | ok a => exact a
  | error => contradiction

end V.Library
