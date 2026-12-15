import V.ArrayRefinement

namespace V.Borrow

/-- Run related traversals for the same number of available visits.
    Both may stop early. The charge of the last transition is included. -/
theorem Traversal.refines {σ τ : Type} {opt : Traversal.Step σ} {src : Traversal.Step τ}
    (rel : σ → τ → Prop)
    (step : ∀ x y, rel x y →
      (opt x = none ∧ src y = none) ∨
      ∃ x' y' i j, opt x = some (x', i) ∧ src y = some (y', j) ∧ rel x' y' ∧ i ≤ j)
    {x y} (start : rel x y) {a b : Nat} (work : a ≤ b) (limit : Nat) :
    rel (run opt x a limit).1 (run src y b limit).1 ∧
      (run opt x a limit).2 ≤ (run src y b limit).2 := by
  induction limit generalizing x y a b with
  | zero => exact ⟨start, work⟩
  | succ _ ih =>
    rw [run, run]
    rcases step x y start with ⟨done, stopped⟩ | ⟨_, _, _, _, left, right, next, paid⟩
    · rw [done, stopped]
      exact ⟨start, work⟩
    · rw [left, right]
      exact ih next (Nat.add_le_add work paid)

namespace Indexed

private theorem max_mono {a b c d : Nat} (x : a ≤ c) (y : b ≤ d) :
    max a b ≤ max c d := by omega

variable {k n : Nat} {r : Rule} {m : List Domain} {d : Domain}
  {α β γ : Type} [Price α] [Price β] [Price γ]

structure Pass.Refines {i j : Nat} (opt : Pass k n i) (src : Pass k n j) : Prop where
  state : opt.state = src.state
  work : opt.work ≤ src.work
  peak : opt.peak.val ≤ src.peak.val

/-- Prices may differ. Compare semantics and frame depth, including the
    decision to continue or break, on every fully initialized state. -/
structure Path.Refines (opt : Path r k m α) (src : Path r k m β) : Prop where
  depth : opt.depth ≤ src.depth
  run : ∀ {n : Nat} (ctx : Scope r m n) (s : State k n),
    let a := opt.run ctx s
    let b := src.run ctx s
    a.val.state = b.val.state ∧ a.val.next = b.val.next ∧
      a.val.work ≤ b.val.work ∧ a.peak.val ≤ b.peak.val

namespace Path.Refines

variable {p : Path r k m α} {q : Path r k m β}

theorem refl (a : Path r k m α) : a.Refines a :=
  ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem trans {t : Path r k m γ} (h : p.Refines q) (g : q.Refines t) : p.Refines t := by
  refine ⟨Nat.le_trans h.depth g.depth, fun ctx s => ?_⟩
  obtain ⟨state, next, work, peak⟩ := h.run ctx s
  obtain ⟨state', next', work', peak'⟩ := g.run ctx s
  exact ⟨state.trans state', next.trans next', Nat.le_trans work work', Nat.le_trans peak peak'⟩

theorem stop : (Path.stop : Path r k m α).Refines (Path.stop : Path r k m β) :=
  ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem advance (next : {n : Nat} → (ctx : Scope r m n) → r.Resume ctx.base) :
    (Path.advance next : Path r k m α).Refines (Path.advance next : Path r k m β) :=
  ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem step (h : p.Refines q) (op : Action k (Scope r m)) :
    (Path.step op p).Refines (Path.step op q) := by
  refine ⟨h.depth, fun ctx s => ?_⟩
  obtain ⟨state, next, work, peak⟩ := h.run ctx (op.run ctx s).val
  exact ⟨state, next, Nat.add_le_add_left work (op.run ctx s).spent, peak⟩

theorem weaken (h : p.Refines q) : (p.weaken (d := d)).Refines q.weaken :=
  ⟨h.depth, fun ctx s => h.run ⟨ctx.base, fun i => ctx.bindings i.succ, ctx.spare⟩ s⟩

theorem branch {u : Path r k m α} {v : Path r k m β} (yes : p.Refines q) (no : u.Refines v)
    {cost : Nat} (test : Vector Word k → Timed Word cost) :
    (Path.branch test p u).Refines (Path.branch test q v) := by
  refine ⟨max_mono yes.depth no.depth, fun ctx s => ?_⟩
  dsimp only [Path.branch]
  split
  · obtain ⟨state, next, work, peak⟩ := yes.run ctx s
    exact ⟨state, next, Nat.add_le_add_left work ((test s.vars).spent + 1), peak⟩
  · obtain ⟨state, next, work, peak⟩ := no.run ctx s
    exact ⟨state, next, Nat.add_le_add_left work ((test s.vars).spent + 1), peak⟩

theorem probe {u : Path r k (d :: m) α} {v : Path r k (d :: m) β}
    (hit : u.Refines v) (miss : p.Refines q) (test : Probe r k d) :
    (Path.probe test u p).Refines (Path.probe test v q) := by
  refine ⟨max_mono hit.depth miss.depth, fun ctx s => ?_⟩
  dsimp only [Path.probe]
  cases (test.check ctx.base s.vars).val with
  | none =>
    obtain ⟨state, next, work, peak⟩ := miss.run ctx s
    exact ⟨state, next, Nat.add_le_add_left work ((test.check ctx.base s.vars).spent + 1), peak⟩
  | some j =>
    obtain ⟨state, next, work, peak⟩ := hit.run (ctx.extend j) s
    exact ⟨state, next, Nat.add_le_add_left work ((test.check ctx.base s.vars).spent + 1), peak⟩

private def aligned {i j : Nat} (x : Bool × State k n × Fin (i + 1))
    (y : Bool × State k n × Fin (j + 1)) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.val ≤ y.2.2.val

private theorem scanSteps {i j : Nat} {a : Traversal.Step (Bool × State k n × Fin (i + 1))}
    {b : Traversal.Step (Bool × State k n × Fin (j + 1))}
    (s : State k n) (limit : Nat)
    (step : ∀ x y, aligned x y →
      (a x = none ∧ b y = none) ∨
      ∃ x' y' i j, a x = some (x', i) ∧ b y = some (y', j) ∧ aligned x' y' ∧ i ≤ j) :
    let x := Traversal.run a (true, s, 0) 2 limit
    let y := Traversal.run b (true, s, 0) 2 limit
    (Pass.mk x.1.2.1 x.2 x.1.2.2).Refines (Pass.mk y.1.2.1 y.2 y.1.2.2) := by
  have start : aligned (i := i) (j := j) (true, s, 0) (true, s, 0) :=
    ⟨rfl, rfl, Nat.le_refl _⟩
  obtain ⟨⟨_, same, peak⟩, work⟩ := Traversal.refines aligned step start (Nat.le_refl 2) limit
  exact ⟨same, work, peak⟩

/-- Compare the whole scan, even when its two proofs of payment use
    different price types (for instance, amortized and uniform). -/
theorem scan {opt : Path bounded k m α} {src : Path bounded k m β}
    (h : opt.Refines src) (ctx : Scope bounded m n) (limit : Limit) (s : State k n) :
    (opt.scan ctx limit s).Refines (src.scan ctx limit s) := by
  unfold Path.scan
  refine scanSteps s (limit.count n ctx.base) ?_
  rintro ⟨run, u, i⟩ ⟨run', v, j⟩ ⟨rfl, rfl, peaks⟩
  cases run with
  | false => exact .inl ⟨rfl, rfl⟩
  | true =>
    obtain ⟨state, next, work, peak⟩ := h.run ctx u
    refine .inr ⟨_, _, _, _, rfl, rfl, ⟨congrArg Option.isSome next, state, ?_⟩, work⟩
    exact max_mono peaks peak

/-- An inner break ends just the inner scan. The next decision belongs
    to the enclosing continuation, entered with the same updated data. -/
theorem nested {a b x y : Path bounded k m Cost}
    (body : a.Refines b) (rest : x.Refines y) (limit : Limit) :
    (Path.nested limit a x).Refines (Path.nested limit b y) := by
  refine ⟨max_mono body.depth rest.depth, fun ctx s => ?_⟩
  have pass := body.scan ctx limit s
  dsimp only [Path.nested, Path.charge]
  rw [pass.state]
  obtain ⟨state, next, work, peak⟩ := rest.run ctx (b.scan ctx limit s).state
  exact ⟨state, next, Nat.add_le_add pass.work work, max_mono pass.peak peak⟩

end Path.Refines

structure Scan.Refines (opt src : Scan k) : Prop where
  depth : opt.depth ≤ src.depth
  run : ∀ {n : Nat} (ctx : Scope bounded [] n) (s : State k n),
    (opt.run ctx s).Refines (src.run ctx s)

namespace Path.Refines

variable {opt src : Path bounded k [] Cost}

theorem once (h : opt.Refines src) : (Scan.once opt).Refines (Scan.once src) := by
  refine ⟨h.depth, fun ctx s => ?_⟩
  obtain ⟨state, _, work, peak⟩ := h.run ctx s
  exact ⟨state, work, peak⟩

theorem uniform (h : opt.Refines src) (limit : Limit) :
    (Scan.uniform limit opt).Refines (Scan.uniform limit src) :=
  ⟨h.depth, fun ctx s => h.scan ctx limit s⟩

variable {cursor : Fin k} {stride : Nat} {a b : Progress cursor stride []}

/-- Changing the payment argument from a per-visit allowance to a
    stride proof requires agreement on the actions and decisions. -/
theorem amortized_uniform (h : a.path.Refines src) (limit : Limit) (pos : 0 < stride)
    (range : a.needsRange = false) (room : a.needsRoom = false) :
    (a.finish limit pos range room).Refines (Scan.uniform limit src) :=
  ⟨h.depth, fun ctx s => h.scan ctx limit s⟩

theorem amortized (h : a.path.Refines b.path) (limit : Limit) (pos : 0 < stride)
    (ar : a.needsRange = false) (ab : a.needsRoom = false)
    (br : b.needsRange = false) (bb : b.needsRoom = false) :
    (a.finish limit pos ar ab).Refines (b.finish limit pos br bb) :=
  ⟨h.depth, fun ctx s => h.scan ctx limit s⟩

end Path.Refines

end Indexed

open Indexed in
/-- A refined scan and continuation preserve the result and buffer of
    the whole edit, including any slot reserved before entering the scan. -/
theorem Tail.Refines.bounded {k : Nat} {room r : Bool} {p q : Tail k room r} {a b : Scan k}
    (rest : p.Refines q) (scan : a.Refines b) :
    (Tail.bounded a p).Refines (Tail.bounded b q) := by
  refine ⟨Indexed.max_mono scan.depth rest.depth, fun buf args slot => ?_⟩
  let start : State k buf.data.size := ⟨buf.data.toVector, args⟩
  let ctx : Scope Indexed.bounded [] buf.data.size := ⟨[], fun i => Fin.elim0 i, buf.capacity - buf.data.size⟩
  have pass := scan.run ctx start
  let follow := fun (t : Tail k room r) (x : State k buf.data.size) =>
    t.run ⟨x.data.toArray, buf.capacity, by simpa using buf.fits⟩ x.vars (by simpa using slot)
  have out : (follow p (a.run ctx start).state).Refines (follow q (b.run ctx start).state) := by
    rw [pass.state]
    exact rest.run _ _ _
  exact ⟨out.result, out.after, Nat.add_le_add pass.work out.work, Indexed.max_mono pass.peak out.peak⟩

end V.Borrow
