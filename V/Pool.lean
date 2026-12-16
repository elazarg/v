import V.Transfer
import V.Funding

namespace V.Pool

/-- Conservative accounting after a prefix. The work column includes the
    advertised costs of jobs and contracted calls, so free is a guaranteed minimum. -/
structure State (p : Pool) where
  store : Store
  host : Nat
  free : Nat
  work : Nat
  burned : Nat
  peakCells : Nat
  peakSlots : Nat
  peakFrames : Nat
  funding : Funding
  funded : funding.Valid p.steps host free
  conserved : host + free + store.held + work + burned = p.steps
  cellCapacity : store.cells ≤ peakCells ∧ peakCells ≤ p.cells
  slotCapacity : store.slots ≤ peakSlots ∧ peakSlots ≤ p.slots
  frameCapacity : peakFrames ≤ p.frames

def initial (p : Pool) : State p where
  store := .empty
  host := p.steps
  free := 0
  work := 0
  burned := 0
  peakCells := 0
  peakSlots := 0
  peakFrames := 0
  funding := {}
  funded := Funding.valid_empty p.steps
  conserved := rfl
  cellCapacity := ⟨Nat.le_refl 0, Nat.zero_le _⟩
  slotCapacity := ⟨Nat.le_refl 0, Nat.zero_le _⟩
  frameCapacity := Nat.zero_le _

variable {p : Pool}

private def requireLimit (needed available : Nat) (failure : Unit → String) :
    Except String (PLift (needed ≤ available)) :=
  if h : needed ≤ available then .ok ⟨h⟩ else .error (failure ())

private def State.requireSteps (s : State p) (need : Nat) :=
  requireLimit need s.free fun _ => s!"need {need} free steps, only {s.free} guaranteed"

private def State.requireFrames (_s : State p) (frames : Nat) :=
  requireLimit frames p.frames fun _ => s!"dispatch needs {frames} frames, capacity {p.frames}"

def State.preflightCall (s : State p) (need frames : Nat) : Except String Unit := do
  let _ ← s.requireSteps need
  let _ ← s.requireFrames frames

theorem State.preflight_ok (s : State p) {need frames : Nat}
    (ok : s.preflightCall need frames = .ok ()) : need ≤ s.free ∧ frames ≤ p.frames := by
  unfold preflightCall requireSteps requireFrames requireLimit at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨by assumption, by assumption⟩

theorem State.preflight_funded (s : State p) {reads grant depth : Nat}
    (steps : reads + grant ≤ s.free) (frames : depth ≤ p.frames) :
    ∀ n, n ≤ grant → s.preflightCall (reads + n) depth = .ok () := by
  intro n le
  have enough := Nat.le_trans (Nat.add_le_add_left le reads) steps
  simp only [preflightCall, requireSteps, requireFrames, requireLimit, enough, frames, ↓reduceDIte]
  rfl

/-- Admission at a compiled function's sufficient storage allowance,
    with argument reads and the dispatch frame included. -/
theorem State.funded_call (s : State p) (f : Linear.Function)
    {pat : Linear.Pattern f.input} (taken : Linear.Pattern.Taken s.store pat)
    (xs : Vector Word f.decl.params.length) (reads : Nat)
    (space : f.requiredSpace.eval (Owned.cells taken.value - 1) xs ≤ p.cells - s.store.cells)
    (steps : reads + ((f.body.charge 1).estimate xs taken.value).grant.eval
      (Owned.cells taken.value - 1) xs ≤ s.free)
    (frames : ((f.body.charge 1).estimate xs taken.value).depth ≤ p.frames) :
    ∃ r, (f.body.charge 1).runChecked xs taken.value (p.cells - s.store.cells)
      (fun need depth => s.preflightCall (reads + need) depth) = .ok r :=
  f.fundedWithSpace xs taken.value _ space _ (s.preflight_funded steps frames)

/-- One shared entry allowance suffices for the original and
    replacement implementations, including nested contract calls. -/
theorem State.portable_callWithSpace {k : Nat} {a b : Linear.Port} (s : State p)
    {pat : Linear.Pattern a} (taken : Linear.Pattern.Taken s.store pat)
    {f g : Linear.Body k a b} {req : Linear.Form k} (h : Linear.Code.PortableAt f g req)
    (xs : Vector Word k) (reads : Nat)
    (space : req.eval (Owned.cells taken.value - 1) xs ≤ p.cells - s.store.cells)
    (steps : reads + (f.estimate xs taken.value).grant.eval (Owned.cells taken.value - 1) xs ≤ s.free)
    (frames : (f.estimate xs taken.value).depth ≤ p.frames) :
    let space := p.cells - s.store.cells
    let check := fun need depth => s.preflightCall (reads + need) depth
    ∃ u v, f.runChecked xs taken.value space check = .ok u ∧
      g.runChecked xs taken.value space check = .ok v ∧
      f.flow.Covers xs v.val ∧ (f.estimate xs taken.value).Covers xs v.val := by
  exact h.funded xs taken.value _ space _ (s.preflight_funded steps frames)

/-- Once input ownership and arguments have been resolved, the same pool
    resources suffice for either body. Word reads are charged outside
    the dispatch. Refusal is a normal receipt, even at zero free cells. -/
theorem State.portable_call {k : Nat} {a b : Linear.Port} (s : State p)
    {pat : Linear.Pattern a} (taken : Linear.Pattern.Taken s.store pat)
    {f g : Linear.Body k a b} (h : Linear.Code.Portable f g)
    (xs : Vector Word k) (reads : Nat)
    (steps : reads + (f.estimate xs taken.value).grant.eval (Owned.cells taken.value - 1) xs ≤ s.free)
    (frames : (f.estimate xs taken.value).depth ≤ p.frames) :
    let space := p.cells - s.store.cells
    let check := fun need depth => s.preflightCall (reads + need) depth
    ∃ u v, f.runChecked xs taken.value space check = .ok u ∧
      g.runChecked xs taken.value space check = .ok v ∧
      f.flow.Covers xs v.val ∧ (f.estimate xs taken.value).Covers xs v.val := by
  exact s.portable_callWithSpace taken h.atZero xs reads (by simp) steps frames

/-- A conservative admission check occurs before any dispatched code runs.
    A release from this transaction cannot pay its own up-front charge.
    The successor owns the new allocation. Scratch also counts any old
    allocation that must survive until the operation completes. -/
def State.admit (s : State p) (t : Transfer s.store) :
    Except String {next : State p // next.work = s.work + t.work ∧
      next.peakCells = max s.peakCells (t.after.cells + t.scratch) ∧
      t.need ≤ s.free ∧ next.free + t.need = s.free + t.give ∧
      next.funding = s.funding.push t.credit t.draw t.release} := do
  let ⟨hd⟩ ← requireLimit t.draw s.host fun _ =>
    s!"cannot draw {t.draw} steps from host balance {s.host}"
  let ⟨hn⟩ ← s.requireSteps t.credit.need
  have refund : t.credit.remaining s.free + t.need = s.free + t.give :=
    t.credit.remaining_balance hn
  let during := t.after.cells + t.scratch
  let ⟨hc⟩ ← requireLimit during p.cells fun _ =>
    let detail := if t.scratch == 0 then "" else s!" ({t.after.cells} after + {t.scratch} temporary)"
    s!"need {during} cells, capacity {p.cells}{detail}"
  let ⟨hj⟩ ← requireLimit t.after.slots p.slots fun _ =>
    s!"need {t.after.slots} task slots, capacity {p.slots}"
  let ⟨hf⟩ ← s.requireFrames t.frames
  return ⟨{
    store := t.after
    host := s.host - t.draw + t.release
    free := t.credit.remaining s.free
    work := s.work + t.work
    burned := s.burned + t.burn
    peakCells := max s.peakCells during
    peakSlots := max s.peakSlots t.after.slots
    peakFrames := max s.peakFrames t.frames
    funding := s.funding.push t.credit t.draw t.release
    funded := s.funded.push t.credit t.draw t.release hd hn
    conserved := by
      have := s.conserved
      have balance := t.balance
      omega
    cellCapacity := ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _),
      Nat.max_le.mpr ⟨s.cellCapacity.2, hc⟩⟩
    slotCapacity := ⟨Nat.le_max_right _ _, Nat.max_le.mpr ⟨s.slotCapacity.2, hj⟩⟩
    frameCapacity := Nat.max_le.mpr ⟨s.frameCapacity, hf⟩
  }, rfl, rfl, hn, refund, rfl⟩

/-- Test a transfer against absolute usage, without consulting the
    current free balance. Billed work includes savings unavailable until
    settlement. A release cannot pay for its own admission. -/
theorem State.admit_iff (s : State p) (t : Transfer s.store) :
    (∃ next, s.admit t = .ok next) ↔
      t.draw ≤ s.host ∧ s.host + s.burned + s.work + s.store.held + t.need ≤ p.steps ∧
      t.after.cells + t.scratch ≤ p.cells ∧ t.after.slots ≤ p.slots ∧ t.frames ≤ p.frames := by
  have enough : t.credit.need ≤ s.free ↔
      s.host + s.burned + s.work + s.store.held + t.need ≤ p.steps := by
    have := s.conserved
    change t.need ≤ s.free ↔ _
    omega
  rw [← enough]
  unfold State.admit State.requireSteps State.requireFrames requireLimit
  clear enough
  by_cases draw : t.draw ≤ s.host <;> simp [draw, Bind.bind, Except.bind]
  by_cases step : t.credit.need ≤ s.free <;> simp [step]
  by_cases cell : t.after.cells + t.scratch ≤ p.cells <;> simp [cell]
  by_cases slot : t.after.slots ≤ p.slots <;> simp [slot]
  by_cases frame : t.frames ≤ p.frames <;> simp [frame, Pure.pure, Except.pure]
  exact ⟨step, t.credit.remaining_balance step⟩

/-- Admission checks the complete reservation against the caller's liquid
    balance. The continuation sees unused loan credits immediately.
    Argument savings arrive only in the audit. -/
theorem State.invoke_balance (s : State p) {env : List Entry} {fn name : String}
    {args : List Expr} {fallback : Option (List Op)} {delivery : Delivery} {success : List Op} {table : Borrow.Table}
    {t : Transfer s.store}
    {preflight : Nat → Nat → Except String Unit}
    (q : quote env s.store (.apply fn name [] args delivery success fallback) table (p.cells - s.store.cells) preflight = .ok t)
    {next} (_admitted : s.admit t = .ok next) :
    t.need ≤ s.free ∧ next.val.free + t.work = s.free ∧
    next.val.free + (t.settle ()).extra + (t.settle ()).spent = s.free := by
  obtain ⟨values, loan, _, call, rfl⟩ := apply_resources q
  simp only [List.isEmpty_nil, ite_true] at call
  obtain ⟨_, cost, paid, _⟩ := invoke_resources call
  obtain ⟨_, _, funded, returned, _⟩ := next.property
  have settled := (loan.withReads values).settle () |>.accounted
  refine ⟨funded, ?_, ?_⟩ <;> simp only [Transfer.withReads] at returned settled ⊢ <;> omega

/-- Keep the operation and its ledger separate so a comparison can
    display selected observations without parsing a rendered trace. -/
structure AuditEvent where
  message : String
  ledger : String
  /-- A separate result delivery has no source operation of its own. -/
  op : Option Op
  need : Nat
  spent : Nat
  returned : Nat
  refusal : Option Refusal
  allowance : Option CallAllowance
  held : Nat
  /-- Retain structured observations only on the audit path. A later
      overwrite or drop must not erase a difference in an earlier step. -/
  after : Store
  result : Option Word
  scalar : Option Nat

/-- The only difference between an admitted balance and an execution is a
    transfer from the work bound back to liquid credits. -/
structure Audit (s : State p) where
  spent : Nat
  extra : Nat
  events : List AuditEvent
  exactSum : spent + extra = s.work

theorem Audit.conservation {s : State p} (a : Audit s) :
    s.host + (s.free + a.extra) + s.store.held + a.spent + s.burned = p.steps := by
  have := a.exactSum
  have h := s.conserved
  omega

structure Plan (p : Pool) where
  state : State p
  execute : Unit → Audit state
  functions : Borrow.Table

def start (p : Pool) (functions : Borrow.Table := {}) : Plan p :=
  ⟨initial p, fun _ => ⟨0, 0, [], rfl⟩, functions⟩

@[inline] private def noTrace {s : State p} (work : Nat) (h : work = s.work) : Unit → Audit s :=
  fun _ => ⟨work, 0, [], h⟩

private def Plan.withoutTrace (plan : Plan p) : Plan p :=
  ⟨plan.state, noTrace plan.state.work rfl, plan.functions⟩

private def Plan.commit (record : Bool) (plan : Plan p) (t : Transfer plan.state.store)
    (op : Option Op := none) :
    Except String (Plan p) := do
  let next ← plan.state.admit t
  if record then
    return ⟨next.val, fun _ =>
      let prior := plan.execute ()
      let event := t.settle ()
      let s := next.val
      let extra := prior.extra + event.extra
      let overlap := if t.scratch == 0 then "" else s!" during={t.after.cells + t.scratch}"
      let ledger := s!"work={event.spent} host={s.host} free={s.free + extra} held={s.store.held} cells={s.store.cells}{overlap} slots={s.store.slots} burned={s.burned}"
      let row : AuditEvent := ⟨event.message, ledger, op, t.need, event.spent, t.give + event.extra,
        (if t.full then some t.refusal else none), t.allowance, s.store.held, t.after, t.result, event.scalar⟩
      ⟨prior.spent + event.spent, extra, row :: prior.events, by
        have h := next.property.1
        have ha := prior.exactSum
        have hb := event.accounted
        unfold extra
        omega⟩, plan.functions⟩
  else
    return ⟨next.val, noTrace next.val.work rfl, plan.functions⟩

/-- Resolve the exit separately from executing either continuation. The
    transfer for a delivered word starts after settling the entire loan. -/
private def route (env : List Entry) (op : Op) (s : Store) (full : Bool) (reason : Refusal)
    (result : Option Word) : Except String (Bool × Option (Transfer s)) := do
  if full then
    match op with
    | .apply _ _ _ _ _ _ (some _) =>
      return (true, none)
    | .apply fn _ _ _ _ _ none =>
      if reason = .short then throw s!"'{fn}' destination too short for commit, missing else block"
      throw s!"'{fn}' could not reserve space, missing else block"
    | _ => throw "unhandled allocation failure"
  match op with
  | .branch .. => return (result.map Fin.val != some 1, none)
  | .apply fn _ _ _ (.push dest) _ _ =>
    let some word := result | throw s!"'{fn}' did not return a word"
    return (false, some (← quote env s (.push dest (.lit word.val))))
  | .apply fn _ _ _ (.bind dest) _ _ =>
    let some word := result | throw s!"'{fn}' did not return a word"
    return (false, some (← bindWord s dest word))
  | _ => return (false, none)

private def Plan.continueWith (record : Bool) (env : List Entry) (op : Op)
    (next : Plan p) (full : Bool) (reason : Refusal) (result : Option Word) :
    Except String (Plan p × Bool) := do
  let (alternate, delivery) ← route env op next.state.store full reason result
  match delivery with
  | none => return (next, alternate)
  | some t => return (← next.commit record t, alternate)

private theorem foldlM_map {α β γ ε : Type} (f : β → α → Except ε β)
    (g : γ → α → Except ε γ) (project : β → γ) (xs : List α)
    (h : ∀ x ∈ xs, ∀ a, g (project a) x = (f a x).map project) (a : β) :
    xs.foldlM g (project a) = (xs.foldlM f a).map project := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons, h x (by simp) a]
    cases f a x with
    | error => rfl
    | ok b => exact ih (fun y hy => h y (by simp [hy])) b

private def Plan.advance (record : Bool) (plan : Plan p) (env : List Entry) (op : Op) :
    Except String (Plan p × Bool) := do
  let space := p.cells - plan.state.store.cells
  let t ← quote env plan.state.store op plan.functions space plan.state.preflightCall
  let next ← plan.commit record t (some op)
  next.continueWith record env op t.full t.refusal t.result

@[simp] private theorem Plan.withoutTrace_state (plan : Plan p) :
    plan.withoutTrace.state = plan.state := rfl

@[simp] private theorem Plan.withoutTrace_functions (plan : Plan p) :
    plan.withoutTrace.functions = plan.functions := rfl

private theorem Plan.commit_withoutTrace (plan : Plan p) (t : Transfer plan.state.store) (obs : Option Op) :
    plan.withoutTrace.commit false t obs = (plan.commit true t obs).map Plan.withoutTrace := by
  unfold Plan.commit
  simp only [Plan.withoutTrace_state]
  cases plan.state.admit t <;> rfl

private def forgetStep (r : Plan p × Bool) : Plan p × Bool :=
  (r.1.withoutTrace, r.2)

private theorem Plan.continueWith_withoutTrace (env : List Entry) (op : Op)
    (next : Plan p) (full : Bool) (reason : Refusal) (result : Option Word) :
    next.withoutTrace.continueWith false env op full reason result =
      (next.continueWith true env op full reason result).map forgetStep := by
  unfold Plan.continueWith
  simp only [Plan.withoutTrace_state]
  cases route env op next.state.store full reason result with
  | error => rfl
  | ok pair =>
    obtain ⟨alternate, delivery⟩ := pair
    cases delivery with
    | none => rfl
    | some t =>
      change ((next.withoutTrace.commit false t).map fun plan => (plan, alternate)) =
        ((next.commit true t).map fun plan => (plan, alternate)).map forgetStep
      rw [Plan.commit_withoutTrace]
      cases next.commit true t <;> rfl

private theorem Plan.advance_withoutTrace (plan : Plan p) (env : List Entry) (op : Op) :
    plan.withoutTrace.advance false env op = (plan.advance true env op).map forgetStep := by
  unfold Plan.advance
  simp only [Plan.withoutTrace_state, Plan.withoutTrace_functions]
  cases quote env plan.state.store op plan.functions (p.cells - plan.state.store.cells)
      plan.state.preflightCall with
  | error => rfl
  | ok t =>
    change (plan.withoutTrace.commit false t (some op) >>= _) =
      (plan.commit true t (some op) >>= _).map forgetStep
    rw [Plan.commit_withoutTrace]
    cases plan.commit true t (some op) with
    | error => rfl
    | ok next => exact next.continueWith_withoutTrace env op t.full t.refusal t.result

/-- Look up source lines only on failure. A nested operation is indexed
    within the combined children of both continuations. -/
private def childError (op : Op) (alternate : Bool) (i : Nat)
    (render : OpSite → String) (site : OpSite) : String :=
  let offset := if alternate then (op.continuation false).length else 0
  render (site.children[offset + i]?.getD default)

private def Plan.finish (record : Bool) (plan : Plan p) (env : List Entry) (op : Op) :
    Except (OpSite → String) (Plan p) := do
  let (next, alternate) ← (plan.advance record env op).mapError fun msg site => site.addContext op msg
  (op.continuation alternate).attach.zipIdx.foldlM
    (fun current sub => (current.finish record env sub.1.val).mapError
      (childError op alternate sub.2)) next
termination_by sizeOf op
decreasing_by exact Op.continuation_smaller sub.1.property

private theorem Plan.finish_withoutTrace (plan : Plan p) (env : List Entry) (op : Op) :
    plan.withoutTrace.finish false env op = (plan.finish true env op).map Plan.withoutTrace := by
  rw [Plan.finish.eq_def, Plan.finish.eq_def, Plan.advance_withoutTrace]
  cases plan.advance true env op with
  | error => rfl
  | ok r =>
    obtain ⟨next, alternate⟩ := r
    apply foldlM_map _ _ Plan.withoutTrace (op.continuation alternate).attach.zipIdx _ next
    intro sub _ current
    rw [current.finish_withoutTrace env sub.1.val]
    cases current.finish true env sub.1.val <;> rfl
termination_by sizeOf op
decreasing_by exact Op.continuation_smaller sub.1.property

/-- Resolve worker names on all paths without admitting their transfers. -/
private def validateWorkerName (env : List Entry) (op : Op) : Except String Unit := do
  match op with
  | .spawn _ fn _ _ | .spawnFrom _ fn _ _ =>
    unless (lookup env fn).isSome do throw s!"unknown function '{fn}'"
  | _ => pure ()

private def validateWorkers (env : List Entry) (op : Op) : Except (OpSite → String) Unit := do
  (validateWorkerName env op).mapError fun msg site => site.addContext op msg
  for sub in op.children.attach.zipIdx do
    (validateWorkers env sub.1.val).mapError (childError op false sub.2)
termination_by sizeOf op
decreasing_by exact Op.child_smaller sub.1.property

private def validateChildren (env : List Entry) (op : Op) : Except (OpSite → String) Unit := do
  for sub in op.children.zipIdx do
    (validateWorkers env sub.1).mapError (childError op false sub.2)

private def Plan.appendWith (record : Bool) (plan : Plan p) (env : List Entry) (op : Op) :
    Except (OpSite → String) (Plan p) := do
  validateChildren env op
  plan.finish record env op

private theorem Plan.appendWith_withoutTrace (plan : Plan p) (env : List Entry) (op : Op) :
    plan.withoutTrace.appendWith false env op =
      (plan.appendWith true env op).map Plan.withoutTrace := by
  unfold Plan.appendWith
  cases validateChildren env op with
  | error => rfl
  | ok u => exact plan.finish_withoutTrace env op

/-- Both continuations start after the loan has ended and its refund has
    settled. A result push is an ordinary second transfer, so even the
    returned array can be its destination. Only refusal selects recovery. -/
def Plan.append (plan : Plan p) (env : List Entry) (op : Op) : Except String (Plan p) :=
  (plan.appendWith true env op).mapError (· default)

/-- The source operations with no delivery, handler or child plan. For
    these the state reached by append is precisely the admitted transfer. -/
inductive Basic : Op → Prop where
  | draw : Basic (.draw n)
  | release : Basic (.release n)
  | burn : Basic (.burn n)
  | array : Basic (.array name)
  | drop : Basic (.drop name)
  | move : Basic (.move name dest)
  | push (w : Word) : Basic (.push name (.lit w.val))

theorem Plan.append_basic {plan next : Plan p} {env : List Entry} {op : Op}
    (basic : Basic op) (ok : plan.append env op = .ok next) :
    ∃ t : Transfer plan.state.store, quote env plan.state.store op plan.functions
        (p.cells - plan.state.store.cells) plan.state.preflightCall = .ok t ∧
      ∃ a, plan.state.admit t = .ok a ∧ next.state = a.val ∧ next.state.store = t.after ∧
        next.state.host = plan.state.host - t.draw + t.release ∧
        next.state.burned = plan.state.burned + t.burn := by
  have advance : ∃ alt, plan.advance true env op = .ok (next, alt) := by
    unfold Plan.append Plan.appendWith at ok
    cases basic <;> change (plan.finish true env _).mapError _ = _ at ok <;>
      rw [Plan.finish.eq_def] at ok <;>
      (cases ha : plan.advance true env _ with
      | error => rw [ha] at ok; contradiction
      | ok pair =>
        obtain ⟨z,b⟩ := pair
        rw [ha] at ok
        cases ok
        exact ⟨_, rfl⟩)
  obtain ⟨alt, ha⟩ := advance
  unfold Plan.advance at ha
  cases q : quote env plan.state.store op plan.functions
      (p.cells - plan.state.store.cells) plan.state.preflightCall with
  | error => simp [q, Bind.bind, Except.bind] at ha
  | ok t =>
    refine ⟨t, rfl, ?_⟩
    simp only [q, Bind.bind, Except.bind] at ha
    cases hc : plan.commit true t (some op) with
    | error => rw [hc] at ha; contradiction
    | ok z =>
      rw [hc] at ha
      have eq : next = z := by
        cases basic <;> cases h : t.full <;> rw [h] at ha <;> cases ha <;> rfl
      subst next
      unfold Plan.commit at hc
      cases h : plan.state.admit t with
      | error => rw [h] at hc; contradiction
      | ok a =>
        rw [h] at hc
        cases hc
        refine ⟨_, rfl, rfl, ?_⟩
        obtain ⟨hd, _, hc, hj, hf⟩ := (plan.state.admit_iff t).mp ⟨a,h⟩
        have hn : t.credit.need ≤ plan.state.free := a.property.2.2.1
        unfold State.admit State.requireSteps State.requireFrames requireLimit at h
        simp only [hd, hn, hc, hj, hf, ↓reduceDIte] at h
        cases h
        exact ⟨rfl,rfl,rfl⟩

-- No delivery or continuations follow either of these transfers.
private inductive Direct : Op → Prop where
  | bindOwner : Direct (.bindOwner dest fn source args)
  | drop : Direct (.drop name)

private theorem Plan.append_direct_of_quote (plan : Plan p) (env : List Entry)
    {op : Op} (direct : Direct op)
    {t : Transfer plan.state.store}
    (q : quote env plan.state.store op plan.functions
      (p.cells - plan.state.store.cells) plan.state.preflightCall = .ok t)
    (draw : t.draw ≤ plan.state.host) (steps : t.need ≤ plan.state.free)
    (cells : t.after.cells + t.scratch ≤ p.cells) (slots : t.after.slots ≤ p.slots)
    (frames : t.frames ≤ p.frames) (full : t.full = false) :
    ∃ next, plan.append env op = .ok next ∧
      next.state.store = t.after ∧ next.state.free + t.need = plan.state.free + t.give ∧
      next.state.peakFrames = max plan.state.peakFrames t.frames ∧
      (next.execute ()).extra = (plan.execute ()).extra + (t.settle ()).extra ∧
      (next.execute ()).spent = (plan.execute ()).spent + (t.settle ()).spent := by
  have admitted : ∃ a, plan.state.admit t = .ok a ∧ a.val.store = t.after ∧
      a.val.peakFrames = max plan.state.peakFrames t.frames := by
    have need : t.credit.need ≤ plan.state.free := steps
    unfold State.admit State.requireSteps State.requireFrames requireLimit
    simp only [draw, need, cells, slots, frames, ↓reduceDIte]
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨a, ha, store, peak⟩ := admitted
  have committed : ∃ b, plan.commit true t (some op) = .ok b ∧
      b.state = a.val ∧
      (b.execute ()).extra = (plan.execute ()).extra + (t.settle ()).extra ∧
      (b.execute ()).spent = (plan.execute ()).spent + (t.settle ()).spent := by
    unfold commit
    rw [ha]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, hb, state, settled⟩ := committed
  refine ⟨b, ?_, state ▸ store, ?_, ?_, settled⟩
  · have advance : plan.advance true env op = .ok (b, false) := by
      unfold Plan.advance
      simp only [q, Bind.bind, Except.bind, hb, full]
      cases direct <;> rfl
    unfold append appendWith
    cases direct <;> change (plan.finish true env _).mapError _ = _ <;>
      rw [Plan.finish.eq_def, advance] <;> rfl
  · rw [state]
    exact a.property.2.2.2.1
  · rw [state, peak]

/-- A binding has no delivery or continuations. Once its transfer fits, all
    admission checks pass and the installed store becomes the next state. -/
theorem Plan.append_bind_of_quote (plan : Plan p) (env : List Entry)
    {dest source : OwnShape} {fn : String} {args : List Expr}
    {t : Transfer plan.state.store}
    (q : quote env plan.state.store (.bindOwner dest fn source args) plan.functions
      (p.cells - plan.state.store.cells) plan.state.preflightCall = .ok t)
    (draw : t.draw ≤ plan.state.host) (steps : t.need ≤ plan.state.free)
    (cells : t.after.cells + t.scratch ≤ p.cells) (slots : t.after.slots ≤ p.slots)
    (frames : t.frames ≤ p.frames) (full : t.full = false) :
    ∃ next, plan.append env (.bindOwner dest fn source args) = .ok next ∧
      next.state.store = t.after ∧ next.state.free + t.need = plan.state.free + t.give ∧
      next.state.peakFrames = max plan.state.peakFrames t.frames ∧
      (next.execute ()).extra = (plan.execute ()).extra + (t.settle ()).extra ∧
      (next.execute ()).spent = (plan.execute ()).spent + (t.settle ()).spent :=
  plan.append_direct_of_quote env .bindOwner q draw steps cells slots frames full

/-- Dropping a freshly installed array costs exactly one liquid credit
    and one step of actual work, regardless of its payload or capacity. -/
theorem Plan.drop_buffer_head (plan : Plan p) (env : List Entry)
    {name : String} {buf : Buffer} {tail : List Binding}
    (head : plan.state.store.live = (name, .buffer buf) :: tail)
    (steps : 1 ≤ plan.state.free) :
    ∃ next, plan.append env (.drop name) = .ok next ∧ next.state.store.live = tail ∧
      next.state.free + 1 = plan.state.free ∧
      (next.execute ()).spent = (plan.execute ()).spent + 1 := by
  obtain ⟨t, take, asset, rest⟩ := Store.take_head head
  have q : ∃ x, quote env plan.state.store (.drop name) plan.functions
      (p.cells - plan.state.store.cells) plan.state.preflightCall = .ok x ∧
      x.after = t.rest ∧ x.need = 1 ∧ x.give = 0 ∧ (x.settle ()).spent = 1 ∧
      x.draw = 0 ∧ x.scratch = 0 ∧ x.frames = 0 ∧ x.full = false := by
    obtain ⟨value, _, _, _⟩ := t
    change value = _ at asset
    subst value
    simp only [quote, take, Bind.bind, Except.bind]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨x, quoted, after, need, give, spent, draw, scratch, frames, full⟩ := q
  have cells : t.rest.cells ≤ p.cells := by
    have cap := Nat.le_trans plan.state.cellCapacity.1 plan.state.cellCapacity.2
    rw [Store.cells, t.total_eq] at cap
    exact Nat.le_trans (Nat.le_add_left _ _) cap
  have slots : t.rest.slots ≤ p.slots := by
    have cap := Nat.le_trans plan.state.slotCapacity.1 plan.state.slotCapacity.2
    rw [Store.slots, t.total_eq] at cap
    exact Nat.le_trans (Nat.le_add_left _ _) cap
  obtain ⟨next, ok, store, free, _, _, work⟩ := plan.append_direct_of_quote env .drop quoted
    (by simp [draw]) (by rwa [need]) (by simpa [after, scratch]) (by rwa [after])
    (by simp [frames]) full
  exact ⟨next, ok, by rw [store, after, rest], by simpa [need, give] using free,
    by rw [work, spent]⟩

/-- Every source operation is admitted, in order, including the operations
    between allocation and disposal. Each intermediate plan has a valid State. -/
inductive Admitted (env : List Entry) : Plan p → List Op → Plan p → Prop where
  | done : Admitted env plan [] plan
  | step : plan.append env op = .ok next → Admitted env next ops last →
      Admitted env plan (op :: ops) last

private def walk (record : Bool) (env : List Entry) (plan : Plan p) (index : Nat) (ops : List Op) :
    Except String {last : Plan p // record = true → Admitted env plan ops last} :=
  match ops with
  | [] => .ok ⟨plan, fun _ => .done⟩
  | op :: rest =>
    match h : plan.appendWith record env op with
    | .error render => .error s!"pool operation {index}: {render (p.sites[index - 1]?.getD default)}"
    | .ok next => do
      let last ← walk record env next (index + 1) rest
      return ⟨last.val, fun hr => by
        subst record
        exact .step (by unfold Plan.append; rw [h]; rfl) (last.property rfl)⟩

private theorem walk_withoutTrace (env : List Entry) (plan : Plan p) (index : Nat) (ops : List Op) :
    (walk false env plan.withoutTrace index ops).map Subtype.val =
      (walk true env plan index ops).map (fun r => r.val.withoutTrace) := by
  induction ops generalizing plan index with
  | nil => rfl
  | cons op rest ih =>
    simp only [walk]
    split <;> split
    all_goals
      rename_i h1 _ h2
      rw [Plan.appendWith_withoutTrace, h2] at h1
    · rw [Except.error.inj h1.symm]
      rfl
    · contradiction
    · contradiction
    · have heq := Except.ok.inj h1
      subst_vars
      rename_i next _
      have hw := ih next (index + 1)
      cases hsmall : walk false env next.withoutTrace (index + 1) rest <;>
        cases hlarge : walk true env next (index + 1) rest <;>
        rw [hsmall, hlarge] at hw <;> exact hw

def Linked (env : List Entry) (plan : Plan p) : Prop :=
  ∃ table, Borrow.link p = .ok table ∧ Admitted env (start p table) p.body plan

private def requireClosed (plan : Plan p) (linked : Plan p → Prop) (proof : linked plan) :
    Except String {plan : Plan p // linked plan ∧ plan.state.store.live = []} :=
  match h : plan.state.store.live with
  | [] => .ok ⟨plan, proof, h⟩
  | (name, _) :: _ => .error s!"pool exited with live handle '{name}'"

private theorem requireClosed_withoutTrace (a b : Plan p) (same : a = b.withoutTrace)
    (first second : Plan p → Prop) (h₁ : first a) (h₂ : second b) :
    (requireClosed a first h₁).map Subtype.val =
      (requireClosed b second h₂).map (fun r => r.val.withoutTrace) := by
  subst a
  unfold requireClosed
  simp only [Plan.withoutTrace_state]
  split <;> rfl

private def conflictingName (env : List Entry) (p : Pool) : Option String :=
  (env.find? fun entry =>
    p.wordPrices.any (·.1 == entry.name) || p.functions.any (·.name == entry.name) || p.owners.any (·.name == entry.name)).map (·.name)

private def prepareWith (record : Bool) (env : List Entry) (p : Pool) :
    Except String {plan : Plan p // (record = true → Linked env plan) ∧ plan.state.store.live = []} := do
  if let some name := conflictingName env p then
    throw s!"duplicate function '{name}'"
  match hf : Borrow.link p with
  | .error msg => throw msg
  | .ok table =>
    let result ← walk record env (start p table) 1 p.body
    requireClosed result.val (fun plan => record = true → Linked env plan)
      (fun hr => ⟨table, hf, result.property hr⟩)

def prepare (env : List Entry) (p : Pool) :
    Except String {plan : Plan p // Linked env plan ∧ plan.state.store.live = []} :=
  (prepareWith true env p).map fun r => ⟨r.val, r.property.1 rfl, r.property.2⟩

private theorem prepareWith_withoutTrace (env : List Entry) (p : Pool) :
    (prepareWith false env p).map Subtype.val =
      (prepareWith true env p).map (fun r => r.val.withoutTrace) := by
  unfold prepareWith
  cases conflictingName env p with
  | some => rfl
  | none =>
    simp only
    split
    · rfl
    · rename_i table linked
      have h := walk_withoutTrace env (start p table) 1 p.body
      change (walk false env (start p table) 1 p.body).map Subtype.val = _ at h
      cases hs : walk false env (start p table) 1 p.body <;>
        cases hl : walk true env (start p table) 1 p.body <;>
        rw [hs, hl] at h
      · exact h
      · contradiction
      · contradiction
      · rename_i a b
        exact requireClosed_withoutTrace a.val b.val (Except.ok.inj h) _ _
          (fun hr => ⟨table, linked, a.property hr⟩) (fun hr => ⟨table, linked, b.property hr⟩)

/-- Every admitted closed pool accounts for all initial credits. Execution
    cannot exceed the work bound, and no private balance can escape the pool. -/
theorem closed_balance (plan : Plan p) (closed : plan.state.store.live = []) :
    let a := plan.execute ()
    a.spent ≤ plan.state.work ∧
      plan.state.host + (plan.state.free + a.extra) + a.spent + plan.state.burned = p.steps := by
  intro a
  have eq := a.conservation
  have costs := a.exactSum
  simp [Store.held, Store.total, closed] at eq
  omega

def State.summary (s : State p) : String :=
  s!"pool work<={s.work} host={s.host} free>={s.free} burned={s.burned} peak cells={s.peakCells} slots={s.peakSlots} frames={s.peakFrames}"

def Plan.summary (plan : Plan p) : String :=
  String.intercalate "\n" (plan.functions.summaries ++ [plan.state.summary])

def Plan.lines (plan : Plan p) : List String :=
  let s := plan.state
  let a := plan.execute ()
  let last := s!"total host={s.host} free={s.free + a.extra} work={a.spent} burned={s.burned}"
  a.events.foldl (fun lines e => (e.message ++ " | " ++ e.ledger) :: lines) [last]

def check (env : List Entry) (p : Pool) : Except String String :=
  (prepare env p).map fun r => r.val.summary

/-- Report only admitted, closed plans. As in `check`, discard the audit
    during composition. No execution savings enter the demand. -/
def funding (env : List Entry) (p : Pool) : Except String String :=
  (prepareWith false env p).map fun r => r.val.state.funding.summary r.val.state.work

theorem funding_sound {env : List Entry} {report : String} (h : funding env p = .ok report) :
    ∃ plan : Plan p, Linked env plan ∧ plan.state.store.live = [] ∧
      plan.state.funding.summary plan.state.work = report ∧
      plan.state.funding.Valid p.steps plan.state.host plan.state.free := by
  have same := prepareWith_withoutTrace env p
  unfold funding at h
  cases hs : prepareWith false env p <;> rw [hs] at h same
  · contradiction
  cases hl : prepareWith true env p <;> rw [hl] at same
  · contradiction
  rename_i r
  have eq := Except.ok.inj same
  have reportEq := Except.ok.inj h
  dsimp only at reportEq
  rw [eq] at reportEq
  exact ⟨r.val, r.property.1 rfl, r.property.2, reportEq, r.val.state.funded⟩

private def checkWithoutTrace (env : List Entry) (p : Pool) : Except String String :=
  (prepareWith false env p).map fun r => r.val.summary

/-- Discarding the audit preserves the admitted state and the linked summaries.
    The compiled checker therefore needs no chain of deferred trace events. -/
@[csimp] private theorem check_eq_checkWithoutTrace : @check = @checkWithoutTrace := by
  funext env p
  have h := prepareWith_withoutTrace env p
  unfold check checkWithoutTrace prepare
  cases hsmall : prepareWith false env p <;> cases hlarge : prepareWith true env p <;>
    rw [hsmall, hlarge] at h <;> exact congrArg (Except.map Plan.summary) h.symm

def trace (env : List Entry) (p : Pool) : Except String (List String) :=
  (prepare env p).map fun r => r.val.lines

/-- A successful static check supplies an execution of the whole pool.
    All handles close, all reservations fit, and all steps are accounted for. -/
theorem check_sound {env : List Entry} {report : String} (h : check env p = .ok report) :
    ∃ plan : Plan p, Linked env plan ∧
      plan.state.store.live = [] ∧ plan.summary = report ∧
      trace env p = .ok plan.lines ∧
      plan.state.peakCells ≤ p.cells ∧ plan.state.peakSlots ≤ p.slots ∧
      plan.state.peakFrames ≤ p.frames ∧
      (plan.execute ()).spent ≤ plan.state.work ∧
      plan.state.host + (plan.state.free + (plan.execute ()).extra) +
        (plan.execute ()).spent + plan.state.burned = p.steps := by
  unfold check at h
  cases hp : prepare env p with
  | error msg => rw [hp] at h; contradiction
  | ok r =>
    rw [hp] at h
    exact ⟨r.val, r.property.1, r.property.2, Except.ok.inj h,
      by rw [trace, hp]; rfl, r.val.state.cellCapacity.2, r.val.state.slotCapacity.2,
      r.val.state.frameCapacity, closed_balance r.val r.property.2⟩

end V.Pool
