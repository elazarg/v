import V.Relink
import V.ScanSource

namespace V.Relink

open Borrow Indexed

variable {k n d : Nat} {scope : Nat → Type}

structure Actions (a b : Action k scope) : Prop where
  cost : b.cost ≤ a.cost
  same : ∀ {n} (i : scope n) (s : State k n), (a.run i s).val = (b.run i s).val

theorem Actions.refl (a : Action k scope) : Actions a a :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Actions.seq {a b c e : Action k scope} (l : Actions a b) (r : Actions c e) :
    Actions (a.seq c) (b.seq e) := by
  refine ⟨Nat.add_le_add l.cost r.cost, fun i s => ?_⟩
  simp only [Action.seq, Timed.bind, l.same, r.same]

/-- A scan can change the state used by its next visit. Preserve the
    entire state, including registers that will be read across iterations. -/
theorem Actions.scan {a b : Block k d} (h : Actions a b) (s : State k n) :
    (a.scan s).1 = (b.scan s).1 := by
  suffices ∀ (left : Nat) (ok : left ≤ n / d) (s : State k n) (t u : Nat),
      (a.go s t left ok).1 = (b.go s u left ok).1 from this _ (Nat.le_refl _) s 2 2
  intro left
  induction left with
  | zero => intros; rfl
  | succ l ih =>
    intro ok s t u
    rw [Block.go, Block.go]
    dsimp only
    rw [h.same]
    apply ih

theorem Actions.rate {a b : Block k d} (h : Actions a b) : b.rate ≤ a.rate := by
  unfold Block.rate
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.add_le_add_right h.cost _) _) _)

theorem Actions.paid {a b : Block k d} (h : Actions a b) (pos : 0 < d) (s : State k n) :
    (b.scan s).2 ≤ 3 + n * a.rate :=
  Nat.le_trans (b.scan_paid pos s) (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.rate) _)

/-- Values carry typed syntax one universe above the executable actions. -/
private theorem lowerBind {R : α → α → Prop} {S : β → β → Prop} {x y : Except String α}
    {f g : α → Except String β} (a : Sim R x y)
    (step : ∀ x y, R x y → Sim S (f x) (g y)) :
    Sim S (x.bind f) (y.bind g) := by
  intro b ok
  cases x with
  | error => contradiction
  | ok v =>
    obtain ⟨w, hw, r⟩ := a _ rfl
    rw [hw]
    exact step v w r _ ok

private abbrev Singles (x y : Single k scope) := Actions x.action y.action

private def Instruction (env : WordEnv) (stmt : IndexStmt) : Prop :=
  ∀ op, stmt.mapExpressions env.resolve = .ok op →
    ∀ (f : ArrayFn) {scope : Nat → Type} (addr : IndexExpr → Except String (Location scope)),
      Sim Singles (instruction f addr stmt) (instruction f addr op)

private def verifyStep (env : WordEnv) :
    (op : IndexStmt) → Except String (PLift (Instruction env op))
  | .load .. | .swap .. => return ⟨by
      intro op ok f scope addr
      rw [IndexStmt.mapExpressions] at ok
      cases ok
      exact Sim.same (R := Singles) (fun _ => Actions.refl _) _⟩
  | .call .. => throw "counted scans cannot invoke array functions"
  | .set x e => do
    let ⟨proof⟩ ← verify env e
    return ⟨by
      intro op ok f scope addr
      simp only [IndexStmt.mapExpressions, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨v, hv, rfl⟩ := ok
      unfold instruction
      apply lowerBind (proof v hv f.params)
      intro a b h
      apply (Sim.same (R := Eq) (fun _ => rfl) (wordIndex f x)).bind
      intro i j eq
      subst j
      apply Sim.ret
      refine ⟨Nat.add_le_add_right h.cost 1, fun i s => ?_⟩
      simp only [Single.assign, Action.assign, Timed.map, Timed.add, h.same]⟩
  | .store array index e => do
    let ⟨proof⟩ ← verify env e
    return ⟨by
      intro op ok f scope addr
      simp only [IndexStmt.mapExpressions, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨v, hv, rfl⟩ := ok
      unfold instruction
      apply lowerBind (proof v hv f.params)
      intro a b h
      apply (Sim.same (R := Eq) (fun _ => rfl) _).bind
      intro i j eq
      subst j
      apply Sim.ret
      refine ⟨Nat.add_le_add_right (Nat.add_le_add_left h.cost i.cost) 1, fun i s => ?_⟩
      simp only [Single.store, Action.store, Timed.bind, Timed.map, Timed.full, Timed.add, h.same]⟩

private abbrev Bodies (x y : ModeledAction k scope) := Actions x.action y.action

private def extend (f : ArrayFn) (addr : IndexExpr → Except String (Location scope))
    (acc : ModeledAction f.params.length scope) (op : IndexStmt) := do
  return acc.seq (← instruction f addr op).toModeledAction

private def Instructions (env : WordEnv) (ops : List IndexStmt) : Prop :=
  ∀ linked, ops.mapM (IndexStmt.mapExpressions env.resolve) = .ok linked →
    ∀ (f : ArrayFn) {scope : Nat → Type} (addr : IndexExpr → Except String (Location scope))
      (a b : ModeledAction f.params.length scope), Bodies a b →
      Sim Bodies (ops.foldlM (extend f addr) a) (linked.foldlM (extend f addr) b)

private def verifySteps (env : WordEnv) :
    (ops : List IndexStmt) → Except String (PLift (Instructions env ops))
  | [] => return ⟨by
      intro linked ok f scope addr a b h
      rw [List.mapM_nil] at ok
      cases ok
      rw [List.foldlM_nil, List.foldlM_nil]
      exact Sim.ret h⟩
  | op :: ops => do
    let ⟨first⟩ ← verifyStep env op
    let ⟨rest⟩ ← verifySteps env ops
    return ⟨by
      intro linked ok f scope addr a b h
      simp only [List.mapM_cons, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨x, hx, xs, hxs, rfl⟩ := ok
      rw [List.foldlM_cons, List.foldlM_cons]
      apply Sim.bind (R := Bodies)
      · unfold extend
        apply (first _ hx f addr).bind
        intro l r eq
        exact Sim.ret (Actions.seq h eq)
      · exact rest _ hxs f addr⟩

/-- A checked scan carries both successful compiler equations. The new
    instructions come from the ordinary linker, with the same source names. -/
structure Scan (env : WordEnv) (f : ArrayFn) (cursor : String) (pos : 0 < d)
    (ops : List IndexStmt) where
  linked : List IndexStmt
  resolved : ops.mapM (IndexStmt.mapExpressions env.resolve) = .ok linked
  before : Block f.params.length d
  after : Block f.params.length d
  original : compileIndexed f cursor d pos ops = .ok before
  candidate : compileIndexed f cursor d pos linked = .ok after
  valid : Actions before after

/-- Compare the linked sources themselves, without executing either
    compiled block in the statement. A single state witnesses both runs. -/
theorem Scan.source {env : WordEnv} {f : ArrayFn} {cursor : String} {pos : 0 < d}
    {ops : List IndexStmt} (c : Scan env f cursor pos ops) (s : State f.params.length n) :
    ∃ out oldWork newWork,
      ScanSource.eval f d ops s = some (out, oldWork) ∧
      ScanSource.eval f d c.linked s = some (out, newWork) ∧
      newWork ≤ 3 + n * c.before.rate := by
  refine ⟨(c.before.scan s).1, (c.before.scan s).2, (c.after.scan s).2, ?_, ?_,
    c.valid.paid pos s⟩
  · exact (ScanSource.adequate f c.original).2 s
  · rw [c.valid.scan s]
    exact (ScanSource.adequate f c.candidate).2 s

def checkScan (env : WordEnv) (f : ArrayFn) (cursor : String) (pos : 0 < d)
    (ops : List IndexStmt) : Except String (Scan env f cursor pos ops) := do
  let ⟨checked⟩ ← verifySteps env ops
  match resolved : ops.mapM (IndexStmt.mapExpressions env.resolve) with
  | .error msg => throw msg
  | .ok linked =>
    have sim : Sim Bodies (compileCounted f cursor d pos ops)
        (compileCounted f cursor d pos linked) := by
      unfold compileCounted
      apply (Sim.same (R := Eq) (fun _ => rfl) (checkCursor f cursor)).bind
      intro _ _ _
      exact checked linked resolved f _ _ _ (Actions.refl _)
    match ha : compileCounted f cursor d pos ops, hb : compileCounted f cursor d pos linked with
    | .error msg, _ | _, .error msg => throw msg
    | .ok a, .ok b =>
      return ⟨linked, resolved, a.action, b.action,
        by rw [compileIndexed, ha]; rfl, by rw [compileIndexed, hb]; rfl, by
          obtain ⟨c, hc, same⟩ := sim a ha
          cases Except.ok.inj (hc.symm.trans hb)
          exact same⟩

end V.Relink
