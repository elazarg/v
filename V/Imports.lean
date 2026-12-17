import V.Provider
import V.Contract
import V.Conservation

/-!
# Using source procedure contracts in open clients

A slot exposes the input and output fields and the published bill and postconditions.
Its implementation is selected by the same signature and price test
as `--against`. A client proof must handle every exit the slot permits.
An exact observation about one provider alone cannot discharge this
obligation.
-/
namespace V.Named
open Static Store

namespace Signature

def contract (b : Signature) : Contract b.Input b.Output where
  requires _ _ := True
  ensures a _ r :=
    let i := (layout b.params).measure
    let j := (layout b.results).measure
    r.2.Fits (b.bill.budget (i.size a)) ∧ j.size r.1 ≤ i.size a + b.bill.growth ∧
      Balanced i j a r ∧ r.2.Valid ∧ Fact.Satisfies b.clauses (i.view a) (j.view r.1)

theorem Implementation.implements {b : Signature} (f : b.Implementation) :
    b.contract.Models (f.code.run sem) := by
  intro x s _
  have cost := f.billed _ x s (Nat.le_refl _)
  exact ⟨cost.1, cost.2, f.shaped.balanced x s, Prog.run_valid Store.valid .., f.facts x s⟩

private def bindBody (a : Procedure) (xs ys : Fields) (bill : Bill) (cs : List Fact.Clause)
    (h : a.params = xs) (k : a.body.ys = ys) (paid : a.bill.covers bill = true)
    (post : a.obeys cs) : Implementation ⟨a.key,xs,ys,bill,cs⟩ := by
  subst xs ys
  refine ⟨.call a.body.code.code, .call a.body.code.shape, ?_, post⟩
  have bound := (Bill.dispatch a.body.code .original a.paid).trans (Bill.refines paid)
  rw [a.body.code.original] at bound
  exact bound

def bind (b : Signature) (a : Procedure) (ok : b.accepts a = true) : b.Implementation := by
  rcases b with ⟨key,xs,ys,bill,cs⟩
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨rfl,h,k⟩,fits⟩,facts⟩ := ok
  exact bindBody a xs ys bill cs h (a.checked.trans k) fits
    (fun x s => Fact.covers_sound facts (a.obeys_declared x s))

theorem bind_self (p : Procedure) (ok : p.signature.accepts p = true) :
    (p.signature.bind p ok).code = (p.implementation .original).code := by
  change _ = Prog.call (p.body.code.link .original)
  rw [p.body.code.original]
  rfl

def resolve (b : Signature) (impl : List Procedure) (ok : impl.any b.accepts = true) : b.Implementation :=
  match h : impl.find? b.accepts with
  | some a => b.bind a (List.find?_some h)
  | none => by
    exfalso
    obtain ⟨a,member,accept⟩ := List.any_eq_true.mp ok
    exact False.elim (List.find?_eq_none.mp h a member accept)

end Signature

/-- The local instructions keep their exact semantics. Calls through a
public slot have only their declared postcondition. -/
inductive Import (api : List Signature) : Type → Type → Type where
  | localOp {i j : Kind} (op : Op i.denote j.denote) : Import api i.denote j.denote
  | invoke (b : Signature) (publicName : b ∈ api) : Import api b.Input b.Output

namespace Import
variable {api : List Signature}

def rules : Rules (Import api)
  | _, _, .localOp op => ⟨fun _ _ => True, fun x s r => r = sem op x s⟩
  | _, _, .invoke b _ => b.contract

abbrev Bindings (api : List Signature) := ∀ b ∈ api, b.Implementation

def table (env : Bindings api) : Link (Import api) Op
  | _, _, .localOp op => .prim op
  | _, _, .invoke b h => (env b h).code

theorem implements (env : Bindings api) : Implements (Prog.linked sem (table env)) rules := by
  intro α β op
  cases op with
  | localOp _ => exact fun _ _ _ => rfl
  | invoke b h => exact (env b h).implements

def resolve (impl spec : List Procedure) (ok : conforms impl spec = true) :
    Bindings (spec.map Procedure.signature) := by
  intro b h
  apply b.resolve impl
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
  exact List.all_eq_true.mp ok p m

/-- Discharge the import side of substitution directly from the Boolean
comparison used for procedure libraries. The client certificate is
independent of the chosen provider. -/
theorem substitute {impl spec : List Procedure} {C : Contract α β}
    {p : Prog (Import (spec.map Procedure.signature)) α β}
    (client : p.Verified rules C) (ok : conforms impl spec = true) :
    C.Models ((p.link (table (resolve impl spec ok))).run sem) :=
  Prog.link_sound client (implements _)

end Import
end V.Named
