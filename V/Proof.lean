import V.Cases
import V.Replace
import Lean.Elab.Tactic.Decide

/-!
# Source objects for Lean proofs

A procedure comes with its typed interface and a proof of ordinary
conformance. Reify only the field layout so that Lean can elaborate
projections without normalizing the parser. The kernel checks the
suggested layout. The source determines the bill, clauses and code.
-/
namespace V.Named

/-- Layouts remain part of the type even when distinct nominal owners have
the same Lean representation. A proof may require an explicit layout. -/
structure Export (source key : String) (params results : Fields) : Type where
  found : (embedded source key).isSome
  accepted :
    let p := (embedded source key).get found
    (Signature.mk key params results p.bill p.clauses).accepts p = true

namespace Export
variable {source key : String} {xs ys : Fields} (f : Export source key xs ys)

def provider : Procedure := (embedded source key).get f.found

def api : Signature := ⟨key, xs, ys, f.provider.bill, f.provider.clauses⟩

def casesOf : f.api.Input → Nat → (f.api.Output → Prop) → Prop :=
  Signature.casesOf (b := f.api) (p := f.provider) f.accepted

theorem certify {law : f.api.Law} (proof : ∀ x s, f.casesOf x s (law x s)) :
    f.api.certifies law f.provider :=
  Signature.certify f.accepted proof

def output (x : f.api.Input) (s : Nat) : f.api.Output :=
  ((f.api.bind f.provider f.accepted).code.run Store.sem x s).1

theorem satisfies {law : f.api.Law} (cert : f.api.certifies law f.provider) (x : f.api.Input)
    (s : Nat) : law x s (f.output x s) :=
  (Signature.certifies_iff (b := f.api) (p := f.provider) f.accepted law).mp cert x s

theorem satisfies_of_eq {law : f.api.Law} (cert : f.api.certifies law f.provider)
    {x : f.api.Input} {s : Nat} {y : f.api.Output} (h : f.output x s = y) : law x s y :=
  h ▸ f.satisfies cert x s

theorem layout_eq : f.provider.params = xs ∧ f.provider.results = ys := by
  have ok : f.api.accepts f.provider = true := f.accepted
  simp only [Signature.accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.1.2

end Export

/-- Bind the number of readers, word arguments and result shape before
using the list-based stream semantics. -/
structure StreamExport (source : String) (sig : Modules.Replacement.Signature) : Type where
  found : (embeddedStream source sig.name).isSome
  matchesSig : Modules.Replacement.signatureStream
    ((embeddedStream source sig.name).get found) = sig

namespace StreamExport
variable {source : String} {sig : Modules.Replacement.Signature} (f : StreamExport source sig)

def provider : Stream.Func := (embeddedStream source sig.name).get f.found

def output (rs : Vector (List Store.Word) sig.readers) (args : Vector Store.Word sig.words) :=
  (f.provider.run rs.toList args.toList).1

end StreamExport

def PublicSequence.owner {src tag label : String} {k : Static.Kind}
    (_ : PublicSequence src tag label k) := Static.Kind.sealed tag k

end V.Named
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

/- Submit a closed equality directly to the kernel. The proof term
is reflexivity, including for continuations and function-valued code. -/
open Lean.Elab.Tactic in
elab "kernel_rfl" : tactic => do
  closeMainGoalUsing `kernel_rfl fun ty _ => do
    let ty ← instantiateMVars ty
    let some (_, _, rhs) := ty.eq? | throwError "expected a closed equality"
    let pf ← mkEqRefl rhs
    let lemmaName ← withOptions (Elab.async.set · false) do mkAuxLemma [] ty pf
    return mkConst lemmaName

end V.Proof
