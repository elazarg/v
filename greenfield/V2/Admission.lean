import V2.Core

/-!
# Admission at each gate

The interpreter for concrete budgets stops at the first unfunded gate.
In particular a callee's dispatch and frame are reserved before entering
its body. Allocation refusal is an ordinary funded value. A rejected gate
returns the required and available amounts at that point.

Primitive semantics are pure. A primitive computes a proposed transition
and its charge as one atomic operation. This model does not bound the host
work of constructing that proposal. A static price can preflight the whole
program without evaluating any primitive.
-/

namespace V2

theorem Usage.Valid.invoke {u : Usage} (h : u.Valid) : u.invoke.Valid :=
  ⟨(Demand.valid_ofGate _ _).seq h.1, h.2.1,
    Int.le_trans h.2.2 (by simp only [Usage.invoke]; omega)⟩

namespace Prog

variable {Op : Type → Type → Type} {α β γ : Type}

def Valid (sem : Sem Op) : Prop :=
  ∀ {A B : Type} (op : Op A B) a s, (sem op a s).2.Valid

theorem run_valid {sem : Sem Op} (h : Valid sem)
    (p : Prog Op α β) (a : α) (s : Nat) : (p.run sem a s).2.Valid := by
  induction p generalizing s with
  | skip | swap | unit | ununit | dist | assoc | inl | inr => exact Usage.valid_zero
  | tick => exact Usage.valid_tick _
  | prim op => exact h op a s
  | seq x y ih ik =>
    simp only [run, thenRun]
    exact (ih _ _).seq (ik _ _)
  | first x ih => exact ih _ _
  | branch x y ih ik =>
    cases a with
    | inl a => exact ih a s
    | inr b => exact ik b s
  | loop n body ih =>
    rw [run]
    induction n generalizing a s with
    | zero => exact Usage.valid_zero
    | succ n hk =>
      simp only [iter, thenRun]
      exact (ih _ _).seq (hk _ _)
  | call body ih => exact (ih a s).invoke

structure Denied where
  need : Budget
  available : Budget
  insufficient : available.steps < need.steps ∨ available.cells < need.cells ∨
    available.frames < need.frames
  deriving Repr

private def denied (u : Usage) (b : Budget) (h : ¬ u.Fits b) : Denied :=
  ⟨⟨u.steps.peak, u.cells.peak, u.frames.peak⟩, b, by dsimp; unfold Usage.Fits at h; omega⟩

private def pay (x : α × Usage) (b : Budget) : Except Denied (α × Usage) :=
  if h : x.2.Fits b then .ok x else .error (denied x.2 b h)

private def next (x : Except Denied (β × Usage)) (k : β → Budget → Except Denied (γ × Usage))
    (b : Budget) : Except Denied (γ × Usage) :=
  x.bind fun r => (k r.1 (r.2.remaining b)).map fun t => (t.1, r.2.seq t.2)

private def loopWithBudget (step : α → Budget → Except Denied (α × Usage)) :
    Nat → α → Budget → Except Denied (α × Usage)
  | 0, a, _ => .ok (a, .zero)
  | n+1, a, b => next (step a b) (loopWithBudget step n) b

private def dispatch : Usage := ⟨.ofGate 1 0, .zero, .ofGate 1 0⟩

private def enter (b : Budget) : Budget := ⟨b.steps - 1, b.cells, b.frames - 1⟩

private def invoke (k : Budget → Except Denied (β × Usage)) (b : Budget) :
    Except Denied (β × Usage) :=
  if h : dispatch.Fits b then
    (k (enter b)).map fun r => (r.1, r.2.invoke)
  else
    .error (denied dispatch b h)

def attempt (sem : Sem Op) {α β : Type} : Prog Op α β → α → Budget → Except Denied (β × Usage)
  | .skip, a, _ => .ok (a, .zero)
  | .tick n, a, b => pay (a, .tick n) b
  | .prim op, a, b => pay (sem op a b.cells) b
  | .seq x y, a, b => next (x.attempt sem a b) (y.attempt sem) b
  | .first x, (a, c), b => (x.attempt sem a b).map fun r => ((r.1, c), r.2)
  | .swap, (a, c), _ => .ok ((c, a), .zero)
  | .unit, a, _ => .ok ((a, ()), .zero)
  | .ununit, (a, _), _ => .ok (a, .zero)
  | .dist, (x, y), _ => .ok (x.elim (fun a => .inl (a, y)) (fun b => .inr (b, y)), .zero)
  | .assoc, ((a, b), c), _ => .ok ((a, b, c), .zero)
  | .inl, a, _ => .ok (.inl a, .zero)
  | .inr, a, _ => .ok (.inr a, .zero)
  | .branch x y, choice, b =>
    choice.elim (fun a => x.attempt sem a b) (fun a => y.attempt sem a b)
  | .loop n body, a, b => loopWithBudget (body.attempt sem) n a b
  | .call body, a, b => invoke (body.attempt sem a) b

def admit (sem : Sem Op) (p : Prog Op α β) (a : α) (b : Budget) : Option (β × Usage) :=
  (p.attempt sem a b).toOption

private def gate (r : α × Usage) (b : Budget) :=
  if r.2.Fits b then some r else none

private theorem gate_zero (a : α) (b : Budget) : gate (a, .zero) b = some (a, .zero) :=
  ite_eq_left (show Usage.zero.Fits b from ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)

private theorem pay_eq (r : α × Usage) (b : Budget) : (pay r b).toOption = gate r b := by
  unfold pay gate
  split <;> rfl

private theorem map_option (x : Except Denied α) (f : α → β) :
    (x.map f).toOption = x.toOption.map f := by
  cases x <;> rfl

private theorem bind_option (x : Except Denied α) (f : α → Except Denied β) :
    (x.bind f).toOption = x.toOption.bind (fun a => (f a).toOption) := by
  cases x <;> rfl

private theorem next_eq {x : Except Denied (β × Usage)}
    {k : β → Budget → Except Denied (γ × Usage)} {r : β × Usage} {f : β → Nat → γ × Usage}
    {b : Budget} (valid : r.2.Valid) (left : x.toOption = gate r b)
    (right : ∀ y budget, (k y budget).toOption = gate (f y budget.cells) budget) :
    (next x k b).toOption = gate (thenRun r f b.cells) b := by
  simp only [next, bind_option, left, map_option, right, gate, thenRun, Usage.seq_fits valid]
  have cells : (r.2.remaining b).cells = r.2.cells.remaining b.cells := rfl
  by_cases h : r.2.Fits b
  · simp only [h, ite_true, true_and, Option.bind_some, cells]
    split <;> rfl
  · simp [h]

private theorem invoke_fits (u : Usage) (b : Budget) :
    u.invoke.Fits b ↔ dispatch.Fits b ∧ u.Fits (enter b) := by
  simp only [Usage.invoke, Usage.Fits, dispatch, enter, Demand.ofGate, Demand.seq, Demand.zero]
  omega

private theorem invoke_eq {k : Budget → Except Denied (β × Usage)} {r : β × Usage} {b : Budget}
    (h : (k (enter b)).toOption = gate r (enter b)) :
    (invoke k b).toOption = gate (r.1, r.2.invoke) b := by
  unfold invoke
  by_cases ok : dispatch.Fits b
  · simp only [ok, dite_true, map_option, h, gate, invoke_fits, true_and]
    split <;> rfl
  · simp [ok, gate, invoke_fits, Except.toOption]

private theorem attempt_eq {sem : Sem Op} (h : Valid sem)
    (p : Prog Op α β) (a : α) (b : Budget) :
    (p.attempt sem a b).toOption = gate (p.run sem a b.cells) b := by
  induction p generalizing b with
  | skip | swap | unit | ununit | dist | assoc | inl | inr =>
    simp only [run, attempt, gate_zero]; rfl
  | tick | prim => exact pay_eq _ _
  | seq x y ih ik => exact next_eq (run_valid h x a b.cells) (ih a b) ik
  | first x ih =>
    obtain ⟨a,c⟩ := a
    simp only [attempt, run, map_option, ih, gate]
    by_cases ok : (x.run sem a b.cells).2.Fits b <;> simp [ok]
  | branch x y ih ik =>
    cases a with
    | inl a => exact ih a b
    | inr a => exact ik a b
  | loop n body ih =>
    rw [attempt, run]
    induction n generalizing a b with
    | zero => exact (gate_zero a b).symm
    | succ n hk => exact next_eq (run_valid h body a b.cells) (ih a b) hk
  | call body ih =>
    rw [attempt, run]
    exact invoke_eq (ih a (enter b))

/-- Admitting each successive gate agrees with checking the exact demand
computed by the reference interpreter for this same free-cell allowance. -/
theorem admit_iff {sem : Sem Op} (h : Valid sem)
    (p : Prog Op α β) (a : α) (b : Budget) (out : β × Usage) :
    p.admit sem a b = some out ↔ p.run sem a b.cells = out ∧ out.2.Fits b := by
  simp only [admit, attempt_eq h, gate]
  split
  · simp_all; rintro rfl; assumption
  · rename_i fail
    constructor
    · simp
    · rintro ⟨rfl, ok⟩; exact (fail ok).elim

/-- A checked price within budget suffices to admit every gate, including
dispatch, and return the same value and receipt as the reference run. -/
theorem check_admits {sem : Sem Op} {price : Price Op} (h : Valid sem)
    (ok : Priced sem price) {p : Prog Op α β} {limit : Usage}
    (yes : check price p limit = true) (a : α) (b : Budget) (funded : limit.Fits b) :
    p.admit sem a b = some (p.run sem a b.cells) :=
  (admit_iff h p a b _).mpr ⟨rfl, funded.mono (check_sound ok yes a b.cells)⟩

end Prog
end V2
