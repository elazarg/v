import V.Linear

namespace V.Linear.Code
open Owned

variable {k : Nat} {a b c : Port}

/-- Extend an owner with an unmarked left sibling, or forget that sibling. -/
def prependUnmarked : Path := ⟨fun _ t => some (.pair .hole t), 1⟩
def keepSecond : Path := ⟨fun _ t => some (t.side true), 1⟩

theorem prependUnmarked_rel {xs : Vector Word k} {x y : Tags} :
    prependUnmarked.Rel xs x (.pair y x) :=
  fun {_ _} _ {_} fit => ⟨_, rfl, .pair .hole fit, Nat.le_of_eq (Nat.zero_add _)⟩

theorem keepSecond_rel {xs : Vector Word k} {x y : Tags} :
    keepSecond.Rel xs (.pair x y) y :=
  fun {_ _} _ {_} fit => ⟨_, rfl, fit.side true, Tags.kept_side_le _ _ true fit⟩

/-- Only word tests are independent of which buffer owns the available
    room. A sibling's spare cells cannot discharge this component's tests. -/
def wordFacts (f : Facts k) : Facts k := { zero := f.zero, positive := f.positive }

theorem wordFacts_hold {f : Facts k} {xs : Vector Word k}
    (h : f.Holds xs i j) : (wordFacts f).Holds xs m n :=
  ⟨h.1, h.2.1, by simp [wordFacts]⟩

def focusFlow (lift : Path → Path) (f : Flow k) : Flow k :=
  ⟨f.edges.map fun (p,e) => (lift p, { e with facts := wordFacts e.facts })⟩

/-- Frame a component receipt with the same additional cells and held
    credits at entry and return. Only the static capacity estimate grows. -/
def framed {B Q : Type} [Footprint B] [Tagged B] [Footprint Q] [Tagged Q]
    {p : Port} {x : a.El} {space : Nat} {args : Vector Word k}
    {flow : Flow k} (r : Receipt x B space) (h : flow.Covers args r)
    (sibling : c.El) (input : p.El) (out : Q)
    (ci : cells input = cells x + cells sibling)
    (co : cells out = cells r.out + cells sibling)
    (hi : held input = held x + held sibling)
    (ho : held out = held r.out + held sibling)
    (lift : Path → Path)
    (ht : ∀ p : Path, p.Rel args (tags x) (tags r.out) → (lift p).Rel args (tags input) (tags out)) :
    {v : Receipt input Q space // (focusFlow lift flow).Covers args v} := by
  refine ⟨⟨out, r.need, r.give, r.work, r.peak, r.frames,
    by have := r.balance; omega, by have := r.fits; omega, r.capacity, r.extra, r.bounded⟩, ?_⟩
  obtain ⟨p, e, mem, rel, bound, facts⟩ := h
  refine ⟨lift p, { e with facts := wordFacts e.facts }, List.mem_map.mpr ⟨(p,e), mem, rfl⟩,
    ht p rel, ?_, wordFacts_hold facts⟩
  have cap : cells x - 1 ≤ cells input - 1 := by omega
  have := e.grant.mono args cap
  have := e.debit.mono args cap
  have := e.peak.mono args cap
  have := e.growth.mono args cap
  simp only [Effect.Covers] at bound ⊢
  omega

/-- Keep an immutable result beside a component receipt while the
    enclosing pair is restored. Only the receipt owns storage. -/
structure WithResult (k : Nat) (a b : Port) (R : Type) where
  flow : Flow k
  run : (args : Vector Word k) → (x : a.El) → (space : Nat) → (Nat → Except String Unit) →
    Except String (R × {r : Receipt x b.El space // flow.Covers args r})

namespace WithResult
variable {R : Type}

def first (f : WithResult k a b R) : WithResult k (.pair a c) (.pair b c) R :=
  ⟨focusFlow (fun p => p.pair .same) f.flow, fun args pair space gate => do
    let (v, ⟨r, h⟩) ← f.run args pair.1 space gate
    return (v, framed (a := a) (B := b.El) (c := c) (p := .pair a c) (Q := (Port.pair b c).El)
      r h pair.2 pair (r.out, pair.2) rfl rfl rfl rfl (fun p => p.pair .same)
      (fun _ h => h.pair Path.same_rel))⟩

def second (f : WithResult k a b R) : WithResult k (.pair c a) (.pair c b) R :=
  ⟨focusFlow (Path.same.pair ·) f.flow, fun args pair space gate => do
    let (v, ⟨r, h⟩) ← f.run args pair.2 space gate
    return (v, framed (a := a) (B := b.El) (c := c) (p := .pair c a) (Q := (Port.pair c b).El)
      r h pair.1 pair (pair.1, r.out)
      (Nat.add_comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _) (Path.same.pair ·)
      (fun _ h => Path.same_rel.pair h))⟩

/-- A projection checks its step before entering the selected component. -/
def step (f : WithResult k a b R) : WithResult k a b R :=
  ⟨f.flow.charge 0, fun args x space gate => do
    gate 1
    let (v, ⟨r, h⟩) ← f.run args x space (fun n => gate (1 + n))
    return (v, ⟨r.charge 0 1, h.charge 0 1⟩)⟩

@[inline] def ofBody (f : Body k a b) : WithResult k a b Unit :=
  ⟨f.flow, fun args x space gate => do return ((), ← f.run args x space gate)⟩

@[inline] def discard (f : WithResult k a b R) : Body k a b :=
  ⟨f.flow, fun args x space gate => (f.run args x space gate).map Prod.snd⟩

end WithResult

/-- The continuation can inspect the result, so a funded run must return
    the same immutable value as well as the same receipt. -/
def WithResult.Responsive {a b : Port} {R : Type} (f : WithResult k a b R) : Prop :=
  ∀ xs x s, ∃ (v : R) (u : {u : Receipt x b.El s // f.flow.Covers xs u}),
    ∀ gate : Nat → Except String Unit,
      (∀ n, n ≤ u.val.need → gate n = .ok ()) → f.run xs x s gate = .ok (v, u)

namespace WithResult.Responsive

variable {R : Type} {f : WithResult k a b R}

theorem ofBody {u : Body k a b} (h : u.Responsive) : (WithResult.ofBody u).Responsive := by
  intro xs x s
  obtain ⟨r, run⟩ := h xs x s
  refine ⟨(), r, fun gate allow => ?_⟩
  simp only [WithResult.ofBody, run gate allow]
  rfl

theorem discard (h : f.Responsive) : f.discard.Responsive := by
  intro xs x s
  obtain ⟨v, r, run⟩ := h xs x s
  refine ⟨r, fun gate allow => ?_⟩
  simp only [WithResult.discard, run gate allow]
  rfl

theorem first (h : f.Responsive) : (f.first (c := c)).Responsive := by
  intro env x s
  obtain ⟨v, u, run⟩ := h env x.1 s
  have result : ∃ r, (f.first (c := c)).run env x s (fun _ => .ok ()) = .ok (v, r) ∧
      r.val.need = u.val.need := by
    simp only [WithResult.first, run (fun _ => .ok ()) (by simp)]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨r, done, need⟩ := result
  refine ⟨v, r, fun check allow => Eq.trans ?_ done⟩
  rw [need] at allow
  simp only [WithResult.first, run check allow, run (fun _ => .ok ()) (by simp)]

theorem second (h : f.Responsive) : (f.second (c := c)).Responsive := by
  intro env x s
  obtain ⟨v, u, run⟩ := h env x.2 s
  have result : ∃ r, (f.second (c := c)).run env x s (fun _ => .ok ()) = .ok (v, r) ∧
      r.val.need = u.val.need := by
    simp only [WithResult.second, run (fun _ => .ok ()) (by simp)]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨r, done, need⟩ := result
  refine ⟨v, r, fun check allow => Eq.trans ?_ done⟩
  rw [need] at allow
  simp only [WithResult.second, run check allow, run (fun _ => .ok ()) (by simp)]

theorem step (h : f.Responsive) : f.step.Responsive := by
  intro env x s
  obtain ⟨v, u, run⟩ := h env x s
  refine ⟨v, ⟨u.val.charge 0 1, u.property.charge 0 1⟩, fun check allow => ?_⟩
  have entry := allow 1 (Nat.le_add_right _ _)
  have inner := run (fun n => check (1 + n)) fun n le => allow _ (Nat.add_le_add_left le _)
  simp only [WithResult.step, entry, inner]
  rfl

end WithResult.Responsive

def first (f : Body k a b) : Body k (.pair a c) (.pair b c) :=
  (WithResult.ofBody f).first.discard

def second (f : Body k a b) : Body k (.pair c a) (.pair c b) :=
  (WithResult.ofBody f).second.discard

variable {args : Vector Word k} {x : a.El} {space : Nat} {gate : Nat → Except String Unit}

theorem first_preserves (f : Body k a b) (y : c.El) {r}
    (h : f.run args x space gate = .ok r) :
    ∃ v, (first (c := c) f).run args (x, y) space gate = .ok v ∧
      v.val.out = (r.val.out, y) ∧ cells v.val.out = cells r.val.out + cells y ∧
      held v.val.out = held r.val.out + held y ∧ v.val.need = r.val.need ∧
      v.val.give = r.val.give ∧ v.val.work = r.val.work ∧
      v.val.extra = r.val.extra ∧ v.val.peak = r.val.peak ∧ v.val.frames = r.val.frames := by
  simp only [first, WithResult.discard, WithResult.first, WithResult.ofBody, h]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem second_preserves (f : Body k a b) (y : c.El) {r}
    (h : f.run args x space gate = .ok r) :
    ∃ v, (second (c := c) f).run args (y, x) space gate = .ok v ∧
      v.val.out = (y, r.val.out) ∧ cells v.val.out = cells y + cells r.val.out ∧
      held v.val.out = held y + held r.val.out ∧ v.val.need = r.val.need ∧
      v.val.give = r.val.give ∧ v.val.work = r.val.work ∧
      v.val.extra = r.val.extra ∧ v.val.peak = r.val.peak ∧ v.val.frames = r.val.frames := by
  simp only [second, WithResult.discard, WithResult.second, WithResult.ofBody, h]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end V.Linear.Code
