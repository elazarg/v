import V2.Trace

/-!
# Intervals of constant storage behavior

A successful reservation stays successful as a pool grows. Each refusal
records the additional cells it needs. Below the smallest such shortfall,
all decisions, charged resources and dropped values stay the same. Only
the reported shortfalls can change. A path without refusals therefore
covers an unbounded final interval.
-/

namespace V2.Store

def Event.clear : Event → Bool
  | .refused _ _ => false
  | .drop _ | .ready _ => true

def Clear (es : List Event) : Prop := es.all Event.clear = true

instance (es : List Event) : Decidable (Clear es) := by unfold Clear; infer_instance

@[simp] theorem clear_append (xs ys : List Event) :
    Clear (xs ++ ys) ↔ Clear xs ∧ Clear ys := by simp [Clear]

theorem clear_iff (es : List Event) : Clear es ↔ ∀ k d, Event.refused k d ∉ es := by
  rw [Clear, List.all_eq_true]
  constructor
  · intro h k d mem
    have bad := h (.refused k d) mem
    contradiction
  · intro h e mem
    cases e with
    | refused k d => exact (h k d mem).elim
    | ready | drop => rfl

def Event.safe (extra : Nat) : Event → Bool
  | .refused _ d => decide (extra < d)
  | .drop _ | .ready _ => true

def SafeUntil (es : List Event) (extra : Nat) : Prop := es.all (Event.safe extra) = true

instance (es : List Event) (extra : Nat) : Decidable (SafeUntil es extra) := by
  unfold SafeUntil
  infer_instance

@[simp] theorem safe_append (xs ys : List Event) (extra : Nat) :
    SafeUntil (xs ++ ys) extra ↔ SafeUntil xs extra ∧ SafeUntil ys extra := by simp [SafeUntil]

theorem safe_iff (es : List Event) (extra : Nat) :
    SafeUntil es extra ↔ ∀ k d, Event.refused k d ∈ es → extra < d := by
  rw [SafeUntil, List.all_eq_true]
  constructor
  · intro h k d mem
    exact of_decide_eq_true (h (.refused k d) mem)
  · intro h e mem
    cases e with
    | refused k d => exact decide_eq_true (h k d mem)
    | ready | drop => rfl

theorem SafeUntil.mono {es : List Event} {m n : Nat} (h : SafeUntil es n) (le : m ≤ n) :
    SafeUntil es m :=
  (safe_iff es m).mpr fun k d mem => Nat.lt_of_le_of_lt le ((safe_iff es n).mp h k d mem)

theorem Clear.safe {es : List Event} (h : Clear es) (extra : Nat) : SafeUntil es extra :=
  (safe_iff es extra).mpr fun k d mem => ((clear_iff es).mp h k d mem).elim

/-- The first possible change in a reservation decision, as a distance
from the probed storage allowance. No refusals gives no finite endpoint. -/
def jump : List Event → Option Nat
  | [] => none
  | .refused _ d :: es => some (min d ((jump es).getD d))
  | _ :: es => jump es

theorem jump_none {es : List Event} (h : jump es = none) : Clear es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | refused => contradiction
    | ready | drop => exact ih h

theorem jump_some {es : List Event} {n extra : Nat} (h : jump es = some n) (lt : extra < n) :
    SafeUntil es extra := by
  induction es generalizing n with
  | nil => contradiction
  | cons e es ih =>
    cases e with
    | ready | drop => exact ih h lt
    | refused k d =>
      simp only [jump, Option.some.injEq] at h
      subst n
      obtain ⟨small, rest⟩ := Nat.lt_min.mp lt
      rw [show Event.refused k d :: es = [.refused k d] ++ es from rfl, safe_append]
      refine ⟨by simp [SafeUntil, Event.safe, small], ?_⟩
      cases hj : jump es with
      | none => exact (jump_none hj).safe _
      | some m => exact ih hj (by simpa [hj] using rest)

variable {α β : Type} {s t : Nat}

/-- Refusal distances may decrease. A clear trace stays identical. -/
private structure Same (ys xs : List Event) : Prop where
  drops : ys.filterMap Event.buffer? = xs.filterMap Event.buffer?
  clear : Clear xs → ys = xs

private theorem Same.refl (xs : List Event) : Same xs xs := ⟨rfl, fun _ => rfl⟩

private theorem Same.append {ys xs vs us : List Event} (a : Same ys xs) (b : Same vs us) :
    Same (ys ++ vs) (xs ++ us) := by
  constructor
  · rw [List.filterMap_append, List.filterMap_append, a.drops, b.drops]
  · intro h
    obtain ⟨l, r⟩ := (clear_append _ _).mp h
    rw [a.clear l, b.clear r]

private theorem reserve_same (b : Buffer) (w : Nat) (le : s ≤ t)
    (ok : SafeUntil ((Prog.prim (Op.reserve w)).history sem observe b s) (t-s)) :
    sem (.reserve w) b t = sem (.reserve w) b s ∧
    Same ((Prog.prim (Op.reserve w)).history sem observe b t)
      ((Prog.prim (Op.reserve w)).history sem observe b s) := by
  by_cases spare : b.data.length + w ≤ b.cap
  · simp only [Prog.history, observe, sem, Buffer.reserve, Buffer.reserveUsage, spare,
      dite_true, ite_true, Sum.elim_inl]
    exact ⟨trivial, .refl _⟩
  by_cases room : max (b.data.length + w) (2*b.cap) ≤ s
  · simp only [Prog.history, observe, sem, Buffer.reserve, Buffer.reserveUsage, spare, room,
      Nat.le_trans room le, dite_false, ite_false, ite_true, Sum.elim_inl]
    exact ⟨trivial, .refl _⟩
  · simp [Prog.history, observe, sem, Buffer.reserve, spare, room, SafeUntil,
      Event.safe, Buffer.required] at ok
    have small : ¬ max (b.data.length + w) (2*b.cap) ≤ t := by omega
    simp only [Prog.history, observe, sem, Buffer.reserve, Buffer.reserveUsage, spare, room,
      small, dite_false, ite_false, Sum.elim_inr]
    exact ⟨trivial, rfl, by intro h; contradiction⟩

private theorem remaining (x : Demand) (le : s ≤ t) :
    x.remaining s ≤ x.remaining t ∧ x.remaining t - x.remaining s ≤ t - s := by
  unfold Demand.remaining
  omega

private theorem same_path (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : SafeUntil (p.history sem observe a s) (t-s)) :
    p.run sem a t = p.run sem a s ∧ Same (p.history sem observe a t) (p.history sem observe a s) := by
  induction p generalizing s t with
  | skip | tick | swap | unit | ununit | dist | assoc | inl | inr => exact ⟨rfl, .refl _⟩
  | prim op =>
    cases op
    case reserve w => exact reserve_same a w le ok
    case request w => exact reserve_same a.1 (min a.2.toNat w) le ok
    all_goals exact ⟨rfl, .refl _⟩
  | seq x y ih ik =>
    rw [Prog.history, safe_append] at ok
    obtain ⟨rx,hx⟩ := ih a le ok.1
    obtain ⟨mono, width⟩ := remaining (x.run sem a s).2.cells le
    obtain ⟨ry,hy⟩ := ik _ mono (ok.2.mono width)
    simp only [Prog.run, Prog.history, Prog.thenRun, rx, ry]
    exact ⟨trivial, hx.append hy⟩
  | first x ih =>
    obtain ⟨a,c⟩ := a
    obtain ⟨r,h⟩ := ih a le ok
    simp only [Prog.run, Prog.history, r]
    exact ⟨trivial, h⟩
  | branch x y ih ik =>
    cases a with
    | inl a => exact ih a le ok
    | inr b => exact ik b le ok
  | loop n body ih =>
    simp only [Prog.run, Prog.history] at *
    induction n generalizing a s t with
    | zero => exact ⟨rfl, .refl _⟩
    | succ n hk =>
      rw [Prog.historyLoop, safe_append] at ok
      obtain ⟨rx,hx⟩ := ih a le ok.1
      obtain ⟨mono, width⟩ := remaining (body.run sem a s).2.cells le
      obtain ⟨ry,hy⟩ := hk _ mono (ok.2.mono width)
      simp only [Prog.iter, Prog.thenRun, Prog.historyLoop, rx, ry]
      exact ⟨trivial, hx.append hy⟩
  | call body ih =>
    obtain ⟨r,h⟩ := ih a le ok
    simp only [Prog.run, Prog.history, r]
    exact ⟨trivial, h⟩

/-- Below the earliest possible change, the exact usage, result and
sequence of dropped buffers match the run at the lower endpoint. -/
theorem interval (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : SafeUntil (p.history sem observe a s) (t-s)) :
    p.run sem a t = p.run sem a s ∧
      (p.history sem observe a t).filterMap Event.buffer? =
      (p.history sem observe a s).filterMap Event.buffer? := by
  obtain ⟨run, events⟩ := same_path p a le ok
  exact ⟨run, events.drops⟩

/-- Once no reservation refuses, the complete trace also stays unchanged. -/
theorem stable (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : Clear (p.history sem observe a s)) :
    p.run sem a t = p.run sem a s ∧
      p.history sem observe a t = p.history sem observe a s := by
  obtain ⟨run, events⟩ := same_path p a le (ok.safe _)
  exact ⟨run, events.clear ok⟩

theorem stable_trace (p : Prog Op α β) (a : α) {s t : Nat} (le : s ≤ t)
    (ok : Clear (p.trace sem observe a s).2) :
    p.trace sem observe a t = p.trace sem observe a s := by
  rw [Prog.trace_eq] at ok
  obtain ⟨r,h⟩ := stable p a le ok
  rw [Prog.trace_eq, Prog.trace_eq, r, h]

/-- Clear history suffices to preserve an admitted run verbatim at all
larger cell allowances with the same opening credit and frame count. -/
theorem stable_admit (p : Prog Op α β) (a : α) (b : Budget) {r : β × Usage}
    (admitted : p.admit sem a b = some r) (ok : Clear (p.history sem observe a b.cells))
    {t : Nat} (le : b.cells ≤ t) :
    p.admit sem a { b with cells := t } = some r := by
  obtain ⟨same, fits⟩ := (Prog.admit_iff valid _ _ _ _).mp admitted
  exact (Prog.admit_iff valid _ _ _ _).mpr
    ⟨(stable p a le ok).1.trans same, fits.1, Nat.le_trans fits.2.1 le, fits.2.2⟩

end V2.Store
