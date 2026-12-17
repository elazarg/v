import V.Proof.Dispatch
import V.Proof.Reduce
import Lean.Elab.Tactic.Rewrite
import Lean.Elab.Command

namespace V.Proof
open Lean Meta Elab Term

private def kind : Static.Kind → TermElabM (TSyntax `term)
  | .unit => `(Static.Kind.unit)
  | .word => `(Static.Kind.word)
  | .buffer => `(Static.Kind.buffer)
  | .pending => `(Static.Kind.pending)
  | .saved => `(Static.Kind.saved)
  | .writer => `(Static.Kind.writer)
  | .sum a b => do `(Static.Kind.sum $(← kind a) $(← kind b))
  | .pair a b => do `(Static.Kind.pair $(← kind a) $(← kind b))
  | .sealed k a => do `(Static.Kind.sealed $(quote k) $(← kind a))

private def fields (xs : Named.Fields) : TermElabM (TSyntax `term) := do
  let fs ← xs.toArray.mapM fun (k, a) => do `(($(quote k), $(← kind a)))
  `([$[$fs],*])

/-- Import one public procedure from a self-contained V library. -/
elab "vproc " key:str " from " src:term : term => do
  let value ← whnf (← elabTerm src (some (mkConst ``String)))
  let .lit (.strVal source) := value | throwErrorAt src "expected a source string or include_str"
  let some p := Named.embedded source key.getString
    | throwErrorAt key "expected an exported procedure of a self-contained V library"
  let t ← `(Named.Export.mk (source := $src) (key := $key)
    (params := $(← fields p.params)) (results := $(← fields p.results))
    (by decide +kernel) (by decide +kernel))
  elabTerm t none

/-- Inspect the checked case equation with the original V parameter names. -/
elab "#v_cases " f:term : command => Command.liftTermElabM do
  let proc ← instantiateMVars (← elabTerm f none)
  let eq ← caseLemma proc
  logInfo m!"{← inferType eq}"

/-- Replace a concrete case obligation with the checked equation.
Use after applying the export's `certify` theorem and introducing its inputs. -/
elab "v_cases" : tactic => Tactic.withMainContext do
  let goal ← Tactic.getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``Named.Export.casesOf 8 do
    throwError "expected an Export.casesOf goal after applying the export's certify theorem and introducing the inputs"
  let eq ← caseLemma target.getAppArgs[4]!
  let r ← goal.rewrite target eq (config := { transparency := .default })
  Tactic.replaceMainGoal ((← goal.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)

/- Submit a closed, optionally quantified equation directly to the kernel.
The proof term is reflexivity under the equation's binders. -/
open Lean.Elab.Tactic in
elab "kernel_rfl" : tactic => do
  closeMainGoalUsing `kernel_rfl fun ty _ => do
    let ty ← instantiateMVars ty
    if ty.hasFVar || ty.hasMVar then throwError "expected a closed equation"
    let pf ← forallTelescope ty fun xs body => do
      let some (_, _, rhs) := body.eq? | throwError "expected a closed equation"
      mkLambdaFVars xs (← mkEqRefl rhs)
    let lemmaName ← withOptions (Elab.async.set · false) do mkAuxLemma [] ty pf
    return mkConst lemmaName

end V.Proof
