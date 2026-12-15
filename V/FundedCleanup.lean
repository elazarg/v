import V.LinkedExit

namespace V.Pool
open Linear

/-! A caller can budget its final drops before learning which provider
    runs or which exit it takes. Start at a checked prefix and spend the
    reference call allowance plus one step per returned array. Afterwards
    only the prefix's unrelated handles remain. The proof covers the
    suffix of a pool in output order, without inspecting array contents
    or using speculative refunds to fund the drops. -/

variable {p : Pool} {k : Nat} {a b : Port}

/-- Ordinary drops can consume bare arrays and the leaves of structural
    products. A nominal wrapper must go through its own interface. -/
inductive ArrayOutputs : {b : Port} → Pattern b → Prop where
  | array : ArrayOutputs (b := .array) (.leaf name)
  | pair {a b : Port} {l : Pattern a} {r : Pattern b} :
      ArrayOutputs l → ArrayOutputs r → ArrayOutputs (.pair l r)

private theorem ArrayOutputs.buffers {pat : Pattern b} (arrays : ArrayOutputs pat)
    (x : b.El) : ∀ e ∈ pat.bindings x, ∃ buf, e.2 = .buffer buf := by
  induction arrays with
  | array =>
    simp [Pattern.bindings, Asset.ofOwner]
    exact ⟨x, rfl⟩
  | pair _ _ left right =>
    intro e mem
    exact (List.mem_append.mp mem).elim (left x.1 e) (right x.2 e)

/-- Each output is the first live handle when its turn comes. -/
private theorem Plan.drop_buffers (plan : Plan p) (env : List Entry)
    (outputs tail : List Binding)
    (installed : plan.state.store.live = outputs ++ tail)
    (arrays : ∀ e ∈ outputs, ∃ buf, e.2 = .buffer buf)
    (steps : outputs.length ≤ plan.state.free) :
    ∃ last, Admitted env plan ((outputs.map Prod.fst).map Op.drop) last ∧
      last.state.store.live = tail ∧ last.state.free + outputs.length = plan.state.free ∧
      (last.execute ()).spent = (plan.execute ()).spent + outputs.length := by
  induction outputs generalizing plan with
  | nil => exact ⟨plan, .done, installed, rfl, rfl⟩
  | cons entry outputs ih =>
    obtain ⟨name, asset⟩ := entry
    obtain ⟨buf, eq⟩ := arrays _ (List.mem_cons_self ..)
    change asset = _ at eq
    subst asset
    rw [List.length_cons] at steps
    obtain ⟨next, ok, store, free, work⟩ :=
      plan.drop_buffer_head env (tail := outputs ++ tail) installed (by omega)
    obtain ⟨last, drops, final, balance, spent⟩ :=
      ih next store (fun e mem => arrays e (List.mem_cons_of_mem _ mem)) (by omega)
    refine ⟨last, .step ok drops, final, ?_, ?_⟩ <;> rw [List.length_cons] <;> omega

/-- The same source binding and cleanup instructions are checked in both
    links. Each drop costs one guaranteed credit and one actual step. -/
def Plan.Cleans (plan : Plan p) (env : List Entry)
    (c : OwnerBinding plan.state.store a b) (grant : Nat) : Prop :=
  ∃ next last, plan.append env (.bindOwner c.dest c.fn c.source c.args) = .ok next ∧
    Admitted env next (c.outputs.names.map Op.drop) last ∧
    last.state.store.live = c.taken.rest.live ∧
    last.state.free + c.outputs.names.length = next.state.free ∧
    (last.execute ()).spent = (next.execute ()).spent + c.outputs.names.length ∧
    plan.state.free ≤ last.state.free + grant + c.outputs.names.length

private theorem Plan.cleanup_of_admitted (plan : Plan p) (env : List Entry)
    (c : OwnerBinding plan.state.store a b) (arrays : ArrayOutputs c.outputs)
    {xs : Vector Word k} {body : Body k a b} (ok : c.Admitted plan env xs body)
    {grant : Nat}
    (bound : c.reads + ((body.charge 1).estimate xs c.taken.value).grant.eval
      (Owned.cells c.taken.value - 1) xs ≤ grant)
    (steps : grant + c.outputs.names.length ≤ plan.state.free) :
    plan.Cleans env c grant := by
  obtain ⟨r, next, _, call, installed, free, _⟩ := ok
  have need := Nat.le_trans (Nat.add_le_add_left r.property.2.1 c.reads) bound
  have enough : c.outputs.names.length ≤ next.state.free := by omega
  rw [← c.outputs.binding_names r.val.out, List.length_map] at enough
  obtain ⟨last, drops, store, balance, spent⟩ :=
    next.drop_buffers env _ _ installed (arrays.buffers r.val.out) enough
  rw [← List.length_map (f := Prod.fst), c.outputs.binding_names] at balance spent
  rw [c.outputs.binding_names] at drops
  exact ⟨next, last, call, drops, store, balance, spent, by omega⟩

/-- Reserve the reference call allowance, including argument reads, plus
    one step per array. Either linked client can run and drop every output
    in order, even if the two calls return different arrays and refunds. -/
theorem Plan.settle_links_cleanup (plan : Plan p) (env : List Entry) {t other : Borrow.Table}
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k)
    {name : String} (left : OwnerAt t name k a b) (right : OwnerAt other name k a b)
    (h : left.compiled.Refines right.compiled)
    (fn : c.fn = name) (args : c.values = xs.toList.map Fin.val)
    (arrays : ArrayOutputs c.outputs) :
    let bound := (left.allowance xs c.taken.value).withReads c.reads
    bound.freeCells ≤ p.cells - plan.state.store.cells →
    bound.grant + c.outputs.names.length ≤ plan.state.free → bound.frames ≤ p.frames →
    Plan.Cleans {plan with functions := t} env c bound.grant ∧
    Plan.Cleans {plan with functions := other} env c bound.grant := by
  intro bound space steps frames
  obtain ⟨first, second⟩ := plan.settle_links env c xs left right h fn args space
    (Nat.le_trans (Nat.le_add_right _ _) steps) frames
  refine ⟨Plan.cleanup_of_admitted {plan with functions := t} env c arrays first ?_ steps,
    Plan.cleanup_of_admitted {plan with functions := other} env c arrays second ?_ steps⟩
  · unfold bound
    rw [left.allowance_eq]
    exact Nat.le_refl _
  · unfold bound
    rw [left.allowance_eq, ← (h.portable.charge 1).estimate xs c.taken.value]
    exact Nat.le_refl _

/-- A single linked client can also be checked against its own allowance.
    This specialization needs no comparison of two clients' flows. -/
theorem Plan.settle_cleanup (plan : Plan p) (env : List Entry) {t : Borrow.Table}
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k)
    {name : String} (owner : OwnerAt t name k a b)
    (fn : c.fn = name) (args : c.values = xs.toList.map Fin.val)
    (arrays : ArrayOutputs c.outputs) :
    let bound := (owner.allowance xs c.taken.value).withReads c.reads
    bound.freeCells ≤ p.cells - plan.state.store.cells →
    bound.grant + c.outputs.names.length ≤ plan.state.free → bound.frames ≤ p.frames →
    Plan.Cleans {plan with functions := t} env c bound.grant := by
  intro bound space steps frames
  exact (plan.settle_links_cleanup env c xs owner owner (.refl _) fn args arrays
    space steps frames).1

namespace LinkedExit

/-- Even when the two providers take different exits, a final drop costs
    one step on either path. An empty residual store gives a closed pool. -/
theorem cleanup (plan : Plan p) (env : List Entry)
    (c : OwnerBinding plan.state.store .array .array) (w : Word)
    (fn : c.fn = "submit") (args : c.values = [w.val])
    (space : 1 ≤ p.cells - plan.state.store.cells)
    (steps : c.reads + (Buffer.capacity c.taken.value + 14) + 1 ≤ plan.state.free)
    (frames : 2 ≤ p.frames) :
    let grant := c.reads + (Buffer.capacity c.taken.value + 14)
    Plan.Cleans {plan with functions := table false} env c grant ∧
    Plan.Cleans {plan with functions := table true} env c grant := by
  have bare (pat : Pattern .array) : ArrayOutputs pat ∧ pat.names.length = 1 := by
    cases pat
    exact ⟨.array, rfl⟩
  obtain ⟨arrays, count⟩ := bare c.outputs
  obtain ⟨cells, grant, depth⟩ := allowance false w c.taken.value
  have both := plan.settle_links_cleanup env c #v[w] (submit false) (submit true)
    refines fn args arrays
  simp only [CallAllowance.withReads, cells, grant, depth, count] at both
  exact both space steps frames

end LinkedExit
end V.Pool
