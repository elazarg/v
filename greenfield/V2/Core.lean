import V2.Resource

/-!
# Typed commands

A product threads two independent owners. A sum selects exactly one
continuation. No structural rule duplicates or discards an input. The
primitive signature determines which reads, writes and releases are legal.
Control charges are explicit, except for the dispatch and frame of a call.
-/
namespace V2

abbrev Sem (Op : Type → Type → Type) :=
  ∀ {α β : Type}, Op α β → α → Nat → β × Usage

abbrev Price (Op : Type → Type → Type) :=
  ∀ {α β : Type}, Op α β → Usage

def Usage.invoke (u : Usage) : Usage :=
  ⟨(Demand.ofGate 1 0).seq u.steps, u.cells, ⟨1 + u.frames.peak, u.frames.net⟩⟩

theorem Usage.invoke_mono {u v : Usage} (h : u.Le v) : u.invoke.Le v.invoke :=
  ⟨Demand.seq_mono (.refl _) h.1, h.2.1, Nat.add_le_add_left h.2.2.1 1, h.2.2.2⟩

inductive Prog (Op : Type → Type → Type) : Type → Type → Type 1 where
  | skip : Prog Op α α
  | tick (n : Nat) : Prog Op α α
  | prim (op : Op α β) : Prog Op α β
  | seq (x : Prog Op α β) (y : Prog Op β γ) : Prog Op α γ
  | first (x : Prog Op α β) : Prog Op (α × γ) (β × γ)
  | swap : Prog Op (α × β) (β × α)
  | unit : Prog Op α (α × Unit)
  | ununit : Prog Op (α × Unit) α
  | dist : Prog Op ((Sum α β) × γ) (Sum (α × γ) (β × γ))
  | assoc : Prog Op ((α × β) × γ) (α × (β × γ))
  | inl : Prog Op α (Sum α β)
  | inr : Prog Op β (Sum α β)
  | branch (x : Prog Op α γ) (y : Prog Op β γ) : Prog Op (Sum α β) γ
  | loop (n : Nat) (body : Prog Op α α) : Prog Op α α
  | call (body : Prog Op α β) : Prog Op α β

namespace Prog

variable {Op : Type → Type → Type} {α β γ : Type}

def second (p : Prog Op α β) : Prog Op (γ × α) (γ × β) :=
  .seq .swap (.seq (.first p) .swap)

/-- The second block sees the free cells actually left by the first block. -/
def thenRun (x : β × Usage) (k : β → Nat → γ × Usage) (s : Nat) : γ × Usage :=
  let r := k x.1 (x.2.cells.remaining s)
  (r.1, x.2.seq r.2)

def iter (step : α → Nat → α × Usage) : Nat → α → Nat → α × Usage
  | 0, a, _ => (a, .zero)
  | n+1, a, s => thenRun (step a s) (iter step n) s

/-- Thread the exact current balance, since saturating subtraction for an
underfunded run need not agree with subtracting the accumulated net use. -/
def iterAcc (step : α → Nat → α × Usage) : Nat → α → Nat → Usage → α × Usage
  | 0, a, _, acc => (a, acc.seq .zero)
  | n+1, a, s, acc =>
    let r := step a s
    iterAcc step n r.1 (r.2.cells.remaining s) (acc.seq r.2)

theorem iterAcc_spec (step : α → Nat → α × Usage) (n : Nat) (a : α) (s : Nat) (acc : Usage) :
    iterAcc step n a s acc = ((iter step n a s).1, acc.seq (iter step n a s).2) := by
  induction n generalizing a s acc with
  | zero => rfl
  | succ n ih => simp only [iterAcc, ih, iter, thenRun, Usage.seq_assoc]

def iterTail (step : α → Nat → α × Usage) (n : Nat) (a : α) (s : Nat) : α × Usage :=
  iterAcc step n a s .zero

@[csimp] theorem iter_eq_tail : @iter = @iterTail := by
  funext α step n a s
  simp only [iterTail, iterAcc_spec, Usage.zero_seq]

/-- Reference semantics. This computes the demand for a selected path,
even if the caller has supplied too little to admit that path. -/
def run (sem : Sem Op) {α β : Type} : Prog Op α β → α → Nat → β × Usage
  | .skip, a, _ => (a, .zero)
  | .tick n, a, _ => (a, .tick n)
  | .prim op, a, s => sem op a s
  | .seq x y, a, s => thenRun (x.run sem a s) (y.run sem) s
  | .first x, (a, b), s =>
    let r := x.run sem a s
    ((r.1, b), r.2)
  | .swap, (a,b), _ => ((b,a), .zero)
  | .unit, a, _ => ((a, ()), .zero)
  | .ununit, (a, _), _ => (a, .zero)
  | .dist, (x, y), _ => (x.elim (fun a => .inl (a, y)) (fun b => .inr (b, y)), .zero)
  | .assoc, ((a, b), c), _ => ((a, b, c), .zero)
  | .inl, a, _ => (.inl a, .zero)
  | .inr, b, _ => (.inr b, .zero)
  | .branch x y, choice, s => choice.elim (fun a => x.run sem a s) (fun b => y.run sem b s)
  | .loop n body, a, s => iter (body.run sem) n a s
  | .call body, a, s =>
    let r := body.run sem a s
    (r.1, r.2.invoke)

/-- A path-independent bound, using only published primitive prices.
More precise input-dependent derivations can preserve alternatives at joins. -/
def quote (price : Price Op) {α β : Type} : Prog Op α β → Usage
  | .skip => .zero
  | .tick n => .tick n
  | .prim op => price op
  | .seq x y => (x.quote price).seq (y.quote price)
  | .first x => x.quote price
  | .swap | .unit | .ununit | .dist | .assoc | .inl | .inr => .zero
  | .branch x y => (x.quote price).join (y.quote price)
  | .loop n body => (body.quote price).times n
  | .call body => (body.quote price).invoke

def check (price : Price Op) (p : Prog Op α β) (limit : Usage) : Bool :=
  decide ((p.quote price).Le limit)

/-- The checker only requires a price certificate from each primitive
implementation. The bound is uniform over values and allocation decisions. -/
def Priced (sem : Sem Op) (price : Price Op) : Prop :=
  ∀ {A B : Type} (op : Op A B) a s, (sem op a s).2.Le (price op)

theorem quote_sound {sem : Sem Op} {price : Price Op} (ok : Priced sem price)
    (p : Prog Op α β) (a : α) (s : Nat) : (p.run sem a s).2.Le (p.quote price) := by
  induction p generalizing s with
  | skip | tick | swap | unit | ununit | dist | assoc | inl | inr => exact .refl _
  | prim op => exact ok op a s
  | seq x y ih ik =>
    simp only [run, quote, thenRun]
    exact Usage.seq_mono (ih _ _) (ik _ _)
  | first x ih => exact ih _ _
  | branch x y ih ik =>
    cases a with
    | inl a => exact (ih a s).trans (Usage.le_join_left ..)
    | inr b => exact (ik b s).trans (Usage.le_join_right ..)
  | loop n body ih =>
    simp only [run, quote]
    induction n generalizing a s with
    | zero => exact .refl _
    | succ n hk =>
      simp only [iter, thenRun, Usage.times]
      exact Usage.seq_mono (ih _ _) (hk _ _)
  | call body ih => exact Usage.invoke_mono (ih _ _)

theorem check_sound {sem : Sem Op} {price : Price Op} (ok : Priced sem price)
    {p : Prog Op α β} {limit : Usage} (yes : check price p limit = true)
    (a : α) (s : Nat) : (p.run sem a s).2.Le limit :=
  (quote_sound ok p a s).trans (of_decide_eq_true yes)

end Prog
end V2
