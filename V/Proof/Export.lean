import V.Cases
import V.Proof.Source
import V.Replace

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
structure Export (source : Source) (key : String) (params results : Fields) : Type where
  found : (source.procedure key).isSome
  accepted :
    let p := (source.procedure key).get found
    (Signature.mk key params results p.bill p.clauses).accepts p = true

namespace Export
variable {source : Source} {key : String} {xs ys : Fields} (f : Export source key xs ys)

def provider : Procedure := (source.procedure key).get f.found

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

/-- Recover the lexical helper for a proof of an inlined loan. This view
does not extend the module's exports. A case equation using it is checked
against the program in the actual exported binding. -/
def localLoan? (source : Source) (key : String) : Option Loan.Func := do
  let tokens ← source.body?
  let .ok (_, rest) := Modules.exports.run tokens | none
  let .ok (_, rest) := (types []).run rest | none
  let .ok (lib, _) := Modules.parse {} rest | none
  lib.loans.find? (·.name == key)

def localLoan (source : Source) (key : String) (ok : (localLoan? source key).isSome) : Loan.Func :=
  (localLoan? source key).get ok

end V.Named
