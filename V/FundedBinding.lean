import V.Pool

namespace V.Pool
open Linear

/-- The non-resource checks of one binding. Installation must be possible
    for any result, so a replacement may return different owners. -/
structure OwnerBinding (s : Store) (a b : Port) where
  dest : OwnShape
  fn : String
  source : OwnShape
  args : List Expr
  arguments : Timed (List Nat) (args.map Expr.readCost).sum
  inputs : Pattern a
  outputs : Pattern b
  taken : Pattern.Taken s inputs
  read : Expr.readArgs s args = .ok arguments
  input : Pattern.check a source = .ok inputs
  output : Pattern.check b dest = .ok outputs
  take : inputs.take s = .ok taken
  fresh : (outputs.names ++ taken.rest.live.map Prod.fst).Nodup

variable {p : Pool} {s : Store} {k : Nat} {a b : Port}

def OwnerBinding.values (c : OwnerBinding s a b) := c.arguments.val

def OwnerBinding.reads (c : OwnerBinding s a b) := (c.args.map Expr.readCost).sum

/-- Index lookup by the arity, ports and executable body so that two tables
    can resolve the same call without sharing their private declarations. -/
inductive ResolvesOwner (fs : List Linear.Function) (fn : String) (values : List Nat) :
    {k : Nat} → {a b : Port} → Vector Word k → Body k a b → Prop where
  | resolved (f : Linear.Function) (xs : Vector Word f.decl.params.length)
      (ok : Linear.resolve fs fn values = .ok ⟨f, xs⟩) :
      ResolvesOwner fs fn values (a := f.input) (b := f.output) xs f.body

/-- The same receipt that the dispatch returns accounts for the installed
    handles and the guaranteed liquid balance after the source operation. -/
def OwnerBinding.Admitted (plan : Plan p) (env : List Entry)
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k) (body : Body k a b) : Prop :=
  ∃ r next, (body.charge 1).runChecked xs c.taken.value (p.cells - plan.state.store.cells)
      (fun need depth => plan.state.preflightCall (c.reads + need) depth) = .ok r ∧
    plan.append env (.bindOwner c.dest c.fn c.source c.args) = .ok next ∧
    next.state.store.live = c.outputs.bindings r.val.out ++ c.taken.rest.live ∧
    next.state.free + c.reads + r.val.need = plan.state.free + r.val.give ∧
    next.state.peakFrames = max plan.state.peakFrames ((body.charge 1).estimate xs c.taken.value).depth ∧
    (next.execute ()).spent = (plan.execute ()).spent + c.arguments.spent + r.val.spent ∧
    next.state.free + (next.execute ()).extra + c.arguments.spent + r.val.need =
      plan.state.free + (plan.execute ()).extra + r.val.returned

private theorem binding_slots (pat : Pattern a) (x : a.El) :
    ((pat.bindings x).map (·.2.slots)).sum = 0 := by
  induction pat with
  | @leaf p name => cases p <;> rfl
  | pair l r ih jh => simp [Pattern.bindings, ih, jh]

private theorem residual_slots {rest : Store} {pat : Pattern a} {x : a.El}
    (h : s.live.Perm (pat.bindings x ++ rest.live)) : s.slots = rest.slots := by
  simpa [Store.slots, Store.total, binding_slots] using
    Store.sum_perm (h.map (fun e => e.2.slots))

/-- The actual entry requirement is sufficient when execution is known.
    The specialized grant may overestimate a particular path. -/
theorem OwnerBinding.of_receipt (plan : Plan p) (env : List Entry)
    (c : OwnerBinding plan.state.store a b) {xs : Vector Word k} {body : Body k a b}
    (lookup : ResolvesOwner plan.functions.owners c.fn c.values (a := a) (b := b) xs body)
    (frames : ((body.charge 1).estimate xs c.taken.value).depth ≤ p.frames)
    {r} (run : (body.charge 1).runChecked xs c.taken.value (p.cells - plan.state.store.cells)
      (fun need depth => plan.state.preflightCall (c.reads + need) depth) = .ok r)
    (enough : c.reads + r.val.need ≤ plan.state.free) :
    c.Admitted plan env xs body := by
  cases lookup with
  | resolved f xs resolved =>
    obtain ⟨⟨store, installed⟩, put⟩ := (c.outputs.put_iff c.taken.rest r.val.out).mpr c.fresh
    let allowance := callAllowance f xs c.taken.value
    let check := fun need depth => plan.state.preflightCall (c.reads + need) depth
    let transfer := fun message =>
      { (replaceOwners c.taken c.outputs r.val store installed message).val with
        frames := allowance.frames, allowance := some allowance }
    have bind : ∃ msg, bindOwner plan.functions.owners plan.state.store
        (p.cells - plan.state.store.cells) c.dest c.fn c.source c.values check =
        .ok (transfer msg) := by
      simp only [bindOwner, resolved, c.input, c.output, c.take, check, run, put, dbgTrace,
        ite_self, Bind.bind, Except.bind]
      exact ⟨_, rfl⟩
    obtain ⟨msg, bound⟩ := bind
    have readSteps : c.reads ≤ plan.state.free := Nat.le_trans (Nat.le_add_right _ _) enough
    have pre : plan.state.preflightCall c.reads 0 = .ok () :=
      plan.state.preflight_funded (reads := c.reads) (grant := 0) readSteps (Nat.zero_le _) 0 (Nat.zero_le _)
    have q : quote env plan.state.store (.bindOwner c.dest c.fn c.source c.args) plan.functions
        (p.cells - plan.state.store.cells) plan.state.preflightCall =
        .ok ((transfer msg).withReads c.arguments) := by
      change (do
        plan.state.preflightCall c.reads 0
        let values ← Expr.readArgs plan.state.store c.args
        let t ← bindOwner plan.functions.owners plan.state.store
          (p.cells - plan.state.store.cells) c.dest c.fn c.source values.val check
        pure (t.withReads values)) = _
      rw [pre, c.read]
      unfold OwnerBinding.values at bound
      simp only [Bind.bind, Except.bind, bound]
      rfl
    have cells : (transfer msg).after.cells + (transfer msg).scratch ≤ p.cells := by
      have peak := (replaceOwners c.taken c.outputs r.val store installed msg).property.2.2.2.2.2.2
      exact Nat.le_trans (Nat.le_of_eq peak) (by
        have := r.val.capacity
        have := plan.state.cellCapacity
        omega)
    have slots : store.slots ≤ p.slots := by
      rw [residual_slots (List.Perm.of_eq installed), ← residual_slots c.taken.split]
      exact Nat.le_trans plan.state.slotCapacity.1 plan.state.slotCapacity.2
    obtain ⟨next, append, after, free, peak, extra, spent⟩ :=
      plan.append_bind_of_quote env q (Nat.zero_le _) enough cells slots frames rfl
    change next.state.free + (c.reads + r.val.need) = plan.state.free + r.val.give at free
    refine ⟨r, next, run, append, ?_, ?_, peak, ?_, ?_⟩
    · rw [after]
      exact installed
    · rw [Nat.add_assoc, free]
    · rw [Nat.add_assoc]
      exact spent
    · change (next.execute ()).extra = (plan.execute ()).extra +
        (c.reads - c.arguments.spent + r.val.extra) at extra
      have paid : c.arguments.spent ≤ c.reads := c.arguments.paid
      unfold Owned.Receipt.returned
      omega

private theorem OwnerBinding.of_run (plan : Plan p) (env : List Entry)
    (c : OwnerBinding plan.state.store a b) {xs : Vector Word k} {body : Body k a b}
    (lookup : ResolvesOwner plan.functions.owners c.fn c.values (a := a) (b := b) xs body)
    (steps : c.reads + ((body.charge 1).estimate xs c.taken.value).grant.eval
      (Owned.cells c.taken.value - 1) xs ≤ plan.state.free)
    (frames : ((body.charge 1).estimate xs c.taken.value).depth ≤ p.frames)
    {r} (run : (body.charge 1).runChecked xs c.taken.value (p.cells - plan.state.store.cells)
      (fun need depth => plan.state.preflightCall (c.reads + need) depth) = .ok r) :
    c.Admitted plan env xs body := by
  exact c.of_receipt plan env lookup frames run
    (Nat.le_trans (Nat.add_le_add_left r.property.2.1 c.reads) steps)

/-- The compiled allowance, grant and depth suffice all the way through
    the pool's binding operation, including the initial argument gate. -/
theorem Plan.funded_bind (plan : Plan p) (env : List Entry) (f : Linear.Function)
    (c : OwnerBinding plan.state.store f.input f.output)
    (xs : Vector Word f.decl.params.length)
    (lookup : Linear.resolve plan.functions.owners c.fn c.values = .ok ⟨f, xs⟩)
    (space : f.requiredSpace.eval (Owned.cells c.taken.value - 1) xs ≤
      p.cells - plan.state.store.cells)
    (steps : c.reads + ((f.body.charge 1).estimate xs c.taken.value).grant.eval
      (Owned.cells c.taken.value - 1) xs ≤ plan.state.free)
    (frames : ((f.body.charge 1).estimate xs c.taken.value).depth ≤ p.frames) :
    c.Admitted plan env xs f.body := by
  obtain ⟨r, run⟩ := plan.state.funded_call f c.taken xs c.reads space steps frames
  exact c.of_run plan env (.resolved f xs lookup) steps frames run

/-- The three figures shown by explore suffice for this binding, including
    argument evaluation. Later operations have their own requirements. -/
theorem Plan.admit_at_allowance (plan : Plan p) (env : List Entry) (f : Linear.Function)
    (c : OwnerBinding plan.state.store f.input f.output)
    (xs : Vector Word f.decl.params.length)
    (lookup : Linear.resolve plan.functions.owners c.fn c.values = .ok ⟨f, xs⟩) :
    let a := (callAllowance f xs c.taken.value).withReads c.reads
    a.freeCells ≤ p.cells - plan.state.store.cells →
    a.grant ≤ plan.state.free → a.frames ≤ p.frames →
    c.Admitted plan env xs f.body :=
  plan.funded_bind env f c xs lookup

/-- Substitute a portable body in the function table of a fixed prefix.
    Both bindings use the first body's reservation and the same allowance.
    Neither the returned values nor the exact refunds need agree. -/
theorem Plan.portable_bindWithSpace (plan : Plan p) (env : List Entry) (other : Borrow.Table)
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k)
    {f g : Body k a b} {req : Form k}
    (left : ResolvesOwner plan.functions.owners c.fn c.values (a := a) (b := b) xs f)
    (right : ResolvesOwner other.owners c.fn c.values (a := a) (b := b) xs g)
    (h : Code.PortableAt f g req)
    (space : req.eval (Owned.cells c.taken.value - 1) xs ≤ p.cells - plan.state.store.cells)
    (steps : c.reads + ((f.charge 1).estimate xs c.taken.value).grant.eval
      (Owned.cells c.taken.value - 1) xs ≤ plan.state.free)
    (frames : ((f.charge 1).estimate xs c.taken.value).depth ≤ p.frames) :
    c.Admitted plan env xs f ∧ c.Admitted { plan with functions := other } env xs g := by
  obtain ⟨_, _, run, run', _⟩ :=
    plan.state.portable_callWithSpace c.taken (h.charge 1) xs c.reads space steps frames
  refine ⟨c.of_run plan env left steps frames run, ?_⟩
  rw [(h.charge 1).estimate xs c.taken.value] at steps frames
  exact c.of_run { plan with functions := other } env right steps frames run'

/-- All-space portability covers the same binding even in a full pool. -/
theorem Plan.portable_bind (plan : Plan p) (env : List Entry) (other : Borrow.Table)
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k)
    {f g : Body k a b}
    (left : ResolvesOwner plan.functions.owners c.fn c.values (a := a) (b := b) xs f)
    (right : ResolvesOwner other.owners c.fn c.values (a := a) (b := b) xs g)
    (h : Code.Portable f g)
    (steps : c.reads + ((f.charge 1).estimate xs c.taken.value).grant.eval
      (Owned.cells c.taken.value - 1) xs ≤ plan.state.free)
    (frames : ((f.charge 1).estimate xs c.taken.value).depth ≤ p.frames) :
    c.Admitted plan env xs f ∧ c.Admitted { plan with functions := other } env xs g := by
  obtain ⟨_, _, run, run', _⟩ :=
    plan.state.portable_call c.taken (h.charge 1) xs c.reads steps frames
  refine ⟨c.of_run plan env left steps frames run, ?_⟩
  rw [(h.charge 1).estimate xs c.taken.value] at steps frames
  exact c.of_run { plan with functions := other } env right steps frames run'

end V.Pool
