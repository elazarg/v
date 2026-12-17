import V.Proof.Export

/-!
# Proving a procedure against laws of its direct callees

Local instructions keep their ordinary case rules. A call exposes the
implementation chosen by the linker as a single typed obligation. A law
about that selection suffices to continue with any result it permits.
-/
namespace V.Named
open Static Store

def Signature.Implementation.realizes {b : Signature} (impl : b.Implementation)
    (law : b.Law) : Prop := ∀ x s, law x s (impl.code.run sem x s).1

/-- Distribute over a sum before routing results through the caller's
products. This leaves one continuation for each possible exit. -/
private def exits : (ys : Fields) → Value ys → (Value ys → Prop) → Prop
  | [], r, Q => Q r
  | (_, .sum ..) :: ys, (tag, rest), Q =>
    tag.elim (fun a => exits ys rest fun t => Q (.inl a, t))
             (fun b => exits ys rest fun t => Q (.inr b, t))
  | _ :: ys, (v, rest), Q => exits ys rest fun t => Q (v, t)

private theorem exits_sound (ys : Fields) (r : Value ys) (Q : Value ys → Prop) :
    exits ys r Q → Q r := by
  induction ys with
  | nil => exact id
  | cons f ys ih =>
    rcases f with ⟨_, k⟩
    cases k <;> rcases r with ⟨v, rest⟩
    case sum => cases v <;> exact ih rest _
    all_goals exact ih rest _

/-- A caller can keep the precise entry space (equality) or prove a
space-independent continuation (the total relation). Any widening must
include the actual balance, as required by `boundaryStep_sound`. -/
structure Call (b : Signature) (run : b.Input → Nat → b.Output × Usage)
    (x : b.Input) (allows : Nat → Prop) (Q : Prog.Post b.Output) : Prop where
  result : ∀ s, allows s → Q (run x s)

private def boundaryStep (spaces : Nat → Nat → Prop) : Prog.Transformer Boundary
  | _, _, .localOp op => Store.casesOf op
  | _, _, .invoke b hi ho run => by
    subst_vars
    exact fun x s Q => Call b run x (spaces s) fun r => exits b.results r.1 fun y => Q (y, r.2)

private theorem boundaryStep_sound {spaces : Nat → Nat → Prop} (refl : ∀ s, spaces s s)
    {α β : Type} (op : Boundary α β) (x : α) (s : Nat)
    (Q : Prog.Post β) : boundaryStep spaces op x s Q → Q (Boundary.sem op x s) := by
  cases op with
  | localOp op => exact Store.casesOf_sound op x s Q
  | invoke b hi ho run =>
    subst_vars
    exact fun h => exits_sound b.results (run x s).1 (fun y => Q (y, (run x s).2)) (h.result s (refl s))

/-- Relinking the body of a procedure and selecting a replacement for a
call to that procedure are different operations. -/
structure OpenBody (p : Procedure) (b : Signature) where
  linked : Providers → b.Implementation
  selected : Providers → b.Implementation
  check : (Nat → Nat → Prop) → Providers → b.Input → Nat → (b.Output → Prop) → Prop
  sound : ∀ {spaces}, (∀ s, spaces s s) → ∀ env x s Q,
    check spaces env x s Q → Q ((linked env).code.run sem x s).1
  original : ∀ ok, (b.bind p ok).code = (linked .original).code
  selection : ∀ env, selected env = (env.lookup b).getD (linked env)

def Procedure.openBody (p : Procedure) (b : Signature) (eq : p.signature = b) :
    OpenBody p b := by
  subst b
  refine ⟨p.implementation, p.binding, fun spaces env x s Q =>
    p.body.code.view.check env fun q => q.transform (boundaryStep spaces) x s (fun r => Q r.1),
    ?_, Signature.bind_self p, ?_⟩
  intro spaces refl env x s Q proof
  obtain ⟨q, same, h⟩ := p.body.code.view.sound env _ proof
  have done := Prog.transform_sound (boundaryStep_sound refl) q x s (fun r => Q r.1) h
  rw [same] at done
  exact done
  intro env
  unfold binding
  cases env.lookup p.signature <;> rfl

def OpenBody.casesOf {p b} (body : OpenBody p b) := body.check (fun _ _ => True)

namespace Export
variable {source : Source} {key : String} {xs ys : Fields} (f : Export source key xs ys)

theorem signature_eq : f.provider.signature = f.api := by
  have ok : f.api.accepts f.provider = true := f.accepted
  simp only [Signature.accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  unfold Procedure.signature
  rw [ok.1.1.1, f.provider.checked, f.layout_eq.1, f.layout_eq.2]
  rfl

def body : OpenBody f.provider f.api := f.provider.openBody f.api f.signature_eq

def call (env : Providers) (x : f.api.Input) :=
  Call f.api ((f.body.selected env).code.run sem) x (fun _ => True)

def callAt (env : Providers) (x : f.api.Input) (s : Nat) :=
  Call f.api ((f.body.selected env).code.run sem) x (Eq s)

def assumes (env : Providers) (law : f.api.Law) := (f.body.selected env).realizes law

theorem useLaw {env : Providers} {law : f.api.Law} (ok : f.assumes env law)
    {x : f.api.Input} {Q : Prog.Post f.api.Output}
    (next : ∀ y u s, law x s y → Q (y,u)) : f.call env x Q :=
  ⟨fun s _ => next _ _ s (ok x s)⟩

theorem useLawAt {env : Providers} {law : f.api.Law} (ok : f.assumes env law)
    {x : f.api.Input} {s : Nat} {Q : Prog.Post f.api.Output}
    (next : ∀ y u, law x s y → Q (y,u)) : f.callAt env x s Q :=
  ⟨by rintro _ rfl; exact next _ _ (ok x _)⟩

theorem certifyAt {env : Providers} {law : f.api.Law}
    (proof : ∀ x s, f.body.check Eq env x s (law x s)) :
    (f.body.linked env).realizes law :=
  fun x s => f.body.sound (spaces := Eq) (fun _ => rfl) env x s _ (proof x s)

theorem certifyLinked {env : Providers} {law : f.api.Law}
    (proof : ∀ x s, f.body.casesOf env x s (law x s)) :
    (f.body.linked env).realizes law :=
  fun x s => f.body.sound (spaces := fun _ _ => True) (fun _ => trivial) env x s _ (proof x s)

/-- Use a proof about the linked body at another call site only if the
same environment leaves this procedure in place. -/
theorem assumes_of_linked {env : Providers} {law : f.api.Law}
    (keep : env.lookup f.api = none) (proof : (f.body.linked env).realizes law) :
    f.assumes env law := by
  unfold assumes
  rw [f.body.selection, keep]
  exact proof

/-- The replacement must satisfy the extra law at this very signature. -/
theorem assumes_of_replacement {env : Providers} {law : f.api.Law} {p : Procedure}
    {ok : f.api.accepts p = true}
    (found : env.lookup f.api = some (f.api.bind p ok)) (cert : f.api.certifies law p) :
    f.assumes env law := by
  unfold assumes
  rw [f.body.selection, found]
  exact (Signature.certifies_iff ok law).mp cert

theorem originalLaw {law : f.api.Law} (cert : f.api.certifies law f.provider) :
    f.assumes .original law := by
  unfold assumes
  rw [f.body.selection]
  change (f.body.linked .original).realizes law
  unfold Signature.Implementation.realizes
  rw [← f.body.original f.accepted]
  exact (Signature.certifies_iff f.accepted law).mp cert

theorem certifyOriginal {law : f.api.Law} (proof : (f.body.linked .original).realizes law) :
    f.api.certifies law f.provider := by
  apply (Signature.certifies_iff (b := f.api) (p := f.provider) f.accepted law).mpr
  rw [f.body.original f.accepted]
  exact proof

end Export
end V.Named
