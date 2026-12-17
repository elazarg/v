import V.Imports

/-!
# Additional data laws for named procedures

A Lean client may require a relation beyond the automatic clause
language. Check the ordinary signature first, then establish that
relation on exactly the implementation selected by the binding proof.
The resulting contract includes the ordinary resource and exit facts.
-/
namespace V.Named
open Store

/-- Lex and elaborate a self-contained source through the module checker.
Downstream proofs see only its exports. -/
def embeddedLibrary (source : String) : Option Modules.Project := do
  let .ok tokens := Scalar.lex source | none
  let p ← (Modules.elaborate [⟨"entry", [], tokens, {}⟩]).toOption
  if p.tail.isEmpty then some p else none

def embedded (source key : String) : Option Procedure := do
  (← embeddedLibrary source).procs.find? (·.key == key)

def embeddedStream (source key : String) : Option Stream.Func := do
  let some p := embeddedLibrary source | none
  p.lib.streams.find? (·.name == key)

/-- A published sequence is tied both to the declaration in the library
and to the actual initialized words at its declared path. -/
def sequencePath (source tag label : String) (k : Static.Kind) : Option Fact.Path := do
  let some p := embeddedLibrary source | none
  let ts := p.types
  guard (ts.entries.lookup tag == some k)
  let some (path, .sequence) := (ts.measures tag).lookup label | none
  pure path

structure PublicSequence (source tag label : String) (k : Static.Kind) where
  path : Fact.Path
  published : sequencePath source tag label k = some path
  read : k.denote → List Word
  sound : ∀ x, Fact.locate (k.measure.view x) path = some (.words (read x))

namespace Signature

abbrev Law (b : Signature) := b.Input → Nat → b.Output → Prop

def refineWith (b : Signature) (law : b.Law) : Contract b.Input b.Output where
  requires := b.contract.requires
  ensures x s r := b.contract.ensures x s r ∧ law x s r.1

def certifies (b : Signature) (law : b.Law) (provider : Procedure) : Prop :=
  ∃ ok : b.accepts provider = true,
    (b.refineWith law).Models ((b.bind provider ok).code.run sem)

/-- Reuse the compiled price and ownership proofs. The only additional
obligation is the data law for every input and free-cell allowance. -/
theorem certifies_iff {b : Signature} {p : Procedure} (ok : b.accepts p = true)
    (law : b.Law) :
    b.certifies law p ↔ ∀ x s, law x s (((b.bind p ok).code.run sem x s).1) := by
  constructor
  · rintro ⟨_, model⟩ x s
    exact (model x s trivial).2
  · intro h
    exact ⟨ok, fun x s pre => ⟨(b.bind p ok).implements x s pre, h x s⟩⟩

end Signature

namespace Import
variable {api : List Signature}

abbrev Laws (api : List Signature) := ∀ b ∈ api, b.Law

/-- Unchanged local semantics, with an additional obligation at each import. -/
def withLaws (laws : Laws api) : Rules (Import api)
  | _, _, .localOp op => ⟨fun _ _ => True, fun x s r => r = sem op x s⟩
  | _, _, .invoke b h => b.refineWith (laws b h)

/-- Every slot must have a binding, and the law must hold for the exact
procedure chosen by ordinary resolution. A later matching definition
cannot stand in for the one the client will actually execute. -/
structure Certified (laws : Laws api) (impl : List Procedure) : Prop where
  covered : ∀ b ∈ api, impl.any b.accepts = true
  correct : ∀ (b : Signature) (h : b ∈ api) p, impl.find? b.accepts = some p → b.certifies (laws b h) p

/-- A one-procedure library needs only its own refinement certificate. -/
def singleLaw {b : Signature} (law : b.Law) : Laws [b] := fun _ h =>
  (List.mem_singleton.mp h).symm ▸ law

theorem single_iff {b : Signature} {law : b.Law} {p : Procedure} :
    Certified (singleLaw law) [p] ↔ b.certifies law p := by
  constructor
  · intro proof
    have ok : b.accepts p = true := by simpa using proof.covered b (List.mem_singleton_self b)
    exact proof.correct b (List.mem_singleton_self b) p (by simp [ok])
  · intro proof
    obtain ⟨ok,model⟩ := proof
    constructor
    · intro a h
      obtain rfl := List.mem_singleton.mp h
      simp [ok]
    · intro a h q selected
      obtain rfl := List.mem_singleton.mp h
      obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some selected)
      exact ⟨ok,model⟩

def Certified.bindings {laws : Laws api} {impl : List Procedure}
    (proof : Certified laws impl) : Bindings api :=
  fun b h => b.resolve impl (proof.covered b h)

theorem Certified.implements {laws : Laws api} {impl : List Procedure}
    (proof : Certified laws impl) :
    Implements (Prog.linked sem (table proof.bindings)) (withLaws laws) := by
  intro α β op
  cases op with
  | localOp _ => exact fun _ _ _ => rfl
  | invoke b h =>
    change (b.refineWith (laws b h)).Models
      ((b.resolve impl (proof.covered b h)).code.run sem)
    unfold Signature.resolve
    split
    · rename_i p selected
      exact (proof.correct b h p selected).elim fun _ model => model
    · rename_i missing
      obtain ⟨p, member, accept⟩ := List.any_eq_true.mp (proof.covered b h)
      exact False.elim (List.find?_eq_none.mp missing p member accept)

theorem substituteWith {impl : List Procedure} {laws : Laws api} {C : Contract α β}
    {p : Prog (Import api) α β}
    (client : p.Verified (withLaws laws) C) (proof : Certified laws impl) :
    C.Models ((p.link (table proof.bindings)).run sem) :=
  Prog.link_sound client proof.implements

end Import
end V.Named
