import V.CountedPath
import V.ArrayRefinement

namespace V.Borrow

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

/-- Pointwise refinement lifts to a whole scan, including every
    committed edit before a break. The price types can differ. -/
theorem traverse {opt : Path bounded k m α} {src : Path bounded k m β}
    (h : opt.Refines src) {len : Nat} (scope : Fin len → Scope bounded m n)
    (setup test : Nat) (s : State k n) :
    (opt.traverse scope setup test s).Refines (src.traverse scope setup test s) := by
  let rel := fun (x : Bool × Pass k n opt.depth) (y : Bool × Pass k n src.depth) =>
    x.1 = y.1 ∧ x.2.Refines y.2
  have step : ∀ x y, rel x y → x.1 = false → ∀ i,
      rel (opt.visit scope test x i) (src.visit scope test y i) := by
    rintro ⟨_, u, a, i⟩ ⟨_, v, b, j⟩ ⟨_, same, work, peak⟩ _ t
    change u = v at same
    subst v
    obtain ⟨state, next, paid, depth⟩ := h.run (scope t) u
    exact ⟨congrArg Option.isNone next, state, Nat.add_le_add work (Nat.add_le_add_left paid test),
      max_mono peak depth⟩
  exact (V.Scan.simulation false (stop := Prod.fst) (halt := Prod.fst)
    (step := opt.visit scope test) (visit := src.visit scope test) rel (fun _ _ r => r.1) step
    (s := (false, ⟨s, setup, 0⟩)) (t := (false, ⟨s, setup, 0⟩))
    ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩ len).2

theorem scan {opt : Path bounded k m α} {src : Path bounded k m β}
    (h : opt.Refines src) (ctx : Scope bounded m n) (limit : Limit) (s : State k n) :
    (opt.scan ctx limit s).Refines (src.scan ctx limit s) :=
  h.traverse (fun _ : Fin (limit.count n ctx.base) => ctx) 2 0 s

end Path.Refines

structure Scan.Refines (opt src : Scan k m) : Prop where
  depth : opt.depth ≤ src.depth
  run : ∀ {n : Nat} (ctx : Scope bounded m n) (s : State k n),
    (opt.run ctx s).Refines (src.run ctx s)

/-- A scan can change together with its continuation. Each side supplies
    its own proof that the combined price covers the work. -/
theorem Scan.Refines.thenPath {a b : Scan k m} {p : Path bounded k m α} {q : Path bounded k m β}
    (h : a.Refines b) (rest : p.Refines q) {left : α} {right : β}
    (optPaid : ∀ n, a.cost.eval n + Price.eval p.cost n ≤ Price.eval left n)
    (srcPaid : ∀ n, b.cost.eval n + Price.eval q.cost n ≤ Price.eval right n) :
    (a.thenPath p left optPaid).Refines (b.thenPath q right srcPaid) := by
  refine ⟨max_mono h.depth rest.depth, fun ctx s => ?_⟩
  have pass := h.run ctx s
  dsimp only [Scan.thenPath]
  rw [pass.state]
  obtain ⟨state, next, work, peak⟩ := rest.run ctx (b.run ctx s).state
  exact ⟨state, next, Nat.add_le_add pass.work work, max_mono pass.peak peak⟩

theorem Scan.Refines.before {a b : Scan k m} {p q : Path bounded k m Cost}
    (h : a.Refines b) (rest : p.Refines q) : (a.before p).Refines (b.before q) :=
  h.thenPath rest (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

namespace Path.Refines

variable {opt src : Path bounded k m Cost}

theorem once (h : opt.Refines src) : (Scan.once opt).Refines (Scan.once src) := by
  refine ⟨h.depth, fun ctx s => ?_⟩
  obtain ⟨state, _, work, peak⟩ := h.run ctx s
  exact ⟨state, work, peak⟩

theorem uniform (h : opt.Refines src) (limit : Limit) :
    (Scan.uniform limit opt).Refines (Scan.uniform limit src) :=
  ⟨h.depth, fun ctx s => h.scan ctx limit s⟩

theorem nested {a b : Path bounded k m Cost} (body : a.Refines b) (rest : opt.Refines src)
    (limit : Limit) : (Path.nested limit a opt).Refines (Path.nested limit b src) :=
  (body.uniform limit).before rest

theorem counted {width : Nat} {a b : Path bounded k (.groups d width :: m) Cost}
    (body : a.Refines b) (rest : opt.Refines src) (pos : 0 < width) :
    (a.counted pos opt).Refines (b.counted pos src) := by
  have loop : (a.countedScan pos).Refines (b.countedScan pos) :=
    ⟨body.depth, fun {n} ctx s => body.traverse
      (fun i : Fin ((Domain.groups d width).length n ctx.base) =>
        ctx.extend (d := .groups d width) i) 3 1 s⟩
  exact loop.before rest

variable {src : Path bounded k [] Cost}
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
