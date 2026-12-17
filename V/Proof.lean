import V.Proof.Open
import V.Proof.Dispatch
import V.Proof.Reduce
import Lean.Elab.Term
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

private def literal (e : Expr) : TermElabM String := do
  let .lit (.strVal s) ← whnf e | throwError "expected a source string or include_str"
  return s

private partial def sourceFiles (e : Expr) : TermElabM (List (String × String)) := withIncRecDepth do
  let v ← whnf e
  if v.isAppOf ``List.nil then return []
  unless v.isAppOf ``List.cons do throwError "expected a list of V source files"
  let pair ← whnf v.appFn!.appArg!
  unless pair.isAppOf ``Prod.mk do throwError "expected a filename and source string"
  let path ← literal pair.appFn!.appArg!
  let body ← literal pair.appArg!
  return (path, body) :: (← sourceFiles v.appArg!)

/-- Read the proposed source graph only to infer the layout. The kernel
repeats module resolution when it checks the resulting export. -/
private def readSource (src : TSyntax `term) : TermElabM Named.Source := do
  let v ← whnf (← elabTermEnsuringType src (mkConst ``Named.Source))
  unless v.isAppOf ``Named.Source.mk do throwErrorAt src "expected a closed V source graph"
  return ⟨← literal v.appFn!.appArg!, ← sourceFiles v.appArg!⟩

/-- Import one public procedure from a V library or source graph. -/
elab "vproc " key:str " from " src:term : term => do
  let source ← readSource src
  let some p := source.procedure key.getString
    | throwErrorAt key "expected an exported procedure of a checked V library"
  let t ← `(Named.Export.mk (source := $src) (key := $key)
    (params := $(← fields p.params)) (results := $(← fields p.results))
    (by decide +kernel) (by decide +kernel))
  elabTerm t none

private def readExports (gs : Option (Array (TSyntax `term))) : TermElabM (Option (Array Expr)) :=
  gs.mapM fun args => args.mapM fun g => do instantiateMVars (← elabTerm g none)

/-- Inspect the checked case equation with the original V parameter names. -/
syntax "#v_cases " term (" using " "[" term,* "]")? : command
elab_rules : command
| `(#v_cases $f $[using [$gs,*]]?) => Command.liftTermElabM do
  let proc ← instantiateMVars (← elabTerm f none)
  let eq ← caseLemma proc (← readExports (gs.map (·.getElems)))
  logInfo m!"{← inferType eq}"

/-- Replace a concrete case obligation with the checked equation.
Use after applying the export's `certify` theorem and introducing its inputs. -/
syntax "v_cases" (" using " "[" term,* "]")? : tactic
elab_rules : tactic
| `(tactic| v_cases $[using [$gs,*]]?) => Tactic.withMainContext do
  let goal ← Tactic.getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let imports ← readExports (gs.map (·.getElems))
  let proc ← if imports.isSome then do
      unless target.isAppOfArity ``Named.OpenBody.casesOf 7 &&
          target.getAppArgs[2]!.isAppOfArity ``Named.Export.body 5 do
        throwError "expected a linked case goal after applying certifyLinked and introducing the inputs"
      pure target.getAppArgs[2]!.appArg!
    else do
      unless target.isAppOfArity ``Named.Export.casesOf 8 do
        throwError "expected an Export.casesOf goal after applying the export's certify theorem and introducing the inputs"
      pure target.getAppArgs[4]!
  let eq ← caseLemma proc imports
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
