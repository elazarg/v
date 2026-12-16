import V.FundedBinding
import V.ReplacementProgress

namespace V.Pool
open Linear

variable {p : Pool} {k : Nat} {a b : Port}

/-- The two tables may give the client different private bodies. Only
    the reference client supplies the three resource premises. -/
def Plan.BothAdmitted (plan : Plan p) (env : List Entry) (other : Borrow.Table)
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k)
    (u v : Elaborated k a b) : Prop :=
  ResolvesOwner plan.functions.owners c.fn c.values (a := a) (b := b) xs u.code →
  ResolvesOwner other.owners c.fn c.values (a := a) (b := b) xs v.code →
  u.requiredSpace.eval (Owned.cells c.taken.value - 1) xs ≤ p.cells - plan.state.store.cells →
  c.reads + ((u.code.charge 1).estimate xs c.taken.value).grant.eval
    (Owned.cells c.taken.value - 1) xs ≤ plan.state.free →
  ((u.code.charge 1).estimate xs c.taken.value).depth ≤ p.frames →
  c.Admitted plan env xs u.code ∧ c.Admitted { plan with functions := other } env xs v.code

/-- The resource argument is independent of the way the compiler built
    the client. Keep resolution explicit until the two tables are known. -/
theorem Plan.both_of_refines (plan : Plan p) (env : List Entry) (other : Borrow.Table)
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k)
    {u v : Elaborated k a b} (h : u.Refines v) :
    plan.BothAdmitted env other c xs u v := by
  intro original candidate
  exact plan.portable_bindWithSpace env other c xs original candidate h.portable

/-- From the executable replacement check to pool settlement for a
    client containing a contract call. Resolution of the two client
    bodies in the linked tables is explicit in BothAdmitted. -/
theorem Plan.checked_binding (plan : Plan p) (env : List Entry) (other : Borrow.Table)
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k)
    {f g : Linear.Function} {types candidateTypes : List LinearType} {result}
    (checked : Replacement.check f g types candidateTypes = .ok result)
    (args : Vector (Operand k) f.decl.params.length)
    (before : Elaborated k a f.input) (after : Elaborated k f.output b) :
    ∃ (arity : g.decl.params.length = f.decl.params.length)
      (input : g.input = f.input) (output : g.output = f.output), ∃ ref alt,
      f.interface (f.output.publicExits types) = .ok ref ∧
      g.interface (g.output.publicExits candidateTypes) = .ok alt ∧
      let left := Elaborated.contract f ref.val ref.property args
      let right : Elaborated k f.input f.output :=
        input ▸ output ▸ Elaborated.contract g alt.val alt.property (arity.symm ▸ args)
      plan.BothAdmitted env other c xs (before.pricedSeq (left.pricedSeq after))
        (before.pricedSeq (right.pricedSeq after)) := by
  obtain ⟨arity, input, output, ref, alt, left, right, calls⟩ :=
    Replacement.check_contract checked
  refine ⟨arity, input, output, ref, alt, left, right, ?_⟩
  have client := (Elaborated.Refines.refl before).pricedSeq ((calls args).pricedSeq (.refl after))
  exact plan.both_of_refines env other c xs client

end V.Pool
