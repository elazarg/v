import V2.Store

/-!
# Symbolic resource contracts for owning procedures

Use an upper limit on the total logical size reached by the call as the
variable of each polynomial. Intermediate reserved slots count immediately.
A bound on growth turns any input length into a sufficient limit.
-/
namespace V2.Static
open Store

/-- Constant prices compose through loops and nested calls. A full buffer
has potential equal to its initialized length, so the conditional extra
grant at a loan gate is already covered. -/
def price (n : Nat) : Price Op
  | _, _, .edit e => .tick (e.price n)
  | _, _, .write => .zero
  | _, _, .newBuffer | _, _, .save _ => allocate
  | _, _, .drop | _, _, .release | _, _, .fillSaved => release 1
  | _, _, .fill _ | _, _, .cancel => .zero
  | _, _, .trim => .tick 3
  | _, _, .testLen _ => .tick 2
  | _, _, .gate need give => ⟨.ofGate need (min need give), .zero, .zero⟩
  | _, _, .loanGate base => ⟨.ofGate base base, .zero, .zero⟩
  | _, _, .pushWord | _, _, .push _ => ⟨.ofGate 4 0, .ofGate 3 0, .zero⟩
  | _, _, .request w | _, _, .reserve w => ⟨.ofGate (2+3*w) 0, .ofGate (3*w) 0, .zero⟩

structure Offer where
  steps : Loan.Bound
  cells : Demand
  frames : Demand
  deriving Repr

namespace Offer

def atSize (x : Offer) (n : Nat) : Usage :=
  ⟨.ofGate (x.steps.eval n) 0, x.cells, x.frames⟩

def ofUsage (u : Usage) : Offer := ⟨.lit u.steps.peak, u.cells, u.frames⟩

def seq (x y : Offer) : Offer :=
  ⟨x.steps.plus y.steps, x.cells.seq y.cells, x.frames.seq y.frames⟩

def join (x y : Offer) : Offer :=
  ⟨x.steps.choice y.steps, x.cells.join y.cells, x.frames.join y.frames⟩

def times (x : Offer) (k : Nat) : Offer :=
  ⟨.mul (.lit k) x.steps, x.cells.times k, x.frames.times k⟩

def invoke (x : Offer) : Offer :=
  ⟨x.steps.plus (.lit 1), x.cells, ⟨1 + x.frames.peak, x.frames.net⟩⟩

@[simp] theorem seq_at (x y : Offer) (n : Nat) :
    (x.seq y).atSize n = (x.atSize n).seq (y.atSize n) := by
  simp only [seq, atSize, Usage.seq, Loan.Bound.eval_plus]
  exact congrArg (fun u : Usage => Usage.mk u.steps _ _) (Usage.tick_seq _ _).symm

@[simp] theorem join_at (x y : Offer) (n : Nat) :
    (x.join y).atSize n = (x.atSize n).join (y.atSize n) := by
  simp only [join, atSize, Usage.join, Loan.Bound.eval_choice, Demand.join, Demand.ofGate,
    Usage.mk.injEq, Demand.mk.injEq]
  simp only [true_and, and_true]; omega

@[simp] theorem times_at (x : Offer) (k n : Nat) :
    (x.times k).atSize n = (x.atSize n).times k := by
  induction k with
  | zero => simp [atSize, times, Usage.times, Usage.zero, Loan.Bound.eval, Demand.times, Demand.zero,
      Demand.ofGate]
  | succ k ih =>
    rw [Usage.times, ← ih, ← seq_at]
    simp only [atSize, times, seq, Loan.Bound.eval, Loan.Bound.eval_plus, Demand.times,
      Nat.succ_mul, Nat.add_comm]

@[simp] theorem invoke_at (x : Offer) (n : Nat) : x.invoke.atSize n = (x.atSize n).invoke := by
  simp only [invoke, atSize, Usage.invoke, Demand.seq, Demand.ofGate, Loan.Bound.eval_plus,
    Loan.Bound.eval, Usage.mk.injEq, Demand.mk.injEq]
  simp only [and_true]; constructor <;> omega

end Offer

def offer : {α β : Type} → Prog Op α β → Offer
  | _, _, .prim (.edit e) => ⟨e.formula, .zero, .zero⟩
  | _, _, .prim op => .ofUsage (price 0 op)
  | _, _, .seq p q => (offer p).seq (offer q)
  | _, _, .first p => offer p
  | _, _, .branch p q => (offer p).join (offer q)
  | _, _, .loop k p => (offer p).times k
  | _, _, .call p => (offer p).invoke
  | _, _, .tick n => .ofUsage (.tick n)
  | _, _, _ => .ofUsage .zero

theorem offer_sound (p : Prog Op α β) (n : Nat) :
    (p.quote (price n)).Le ((offer p).atSize n) := by
  induction p with
  | skip | tick | unit | ununit | inl | inr | swap | dist | assoc => exact .refl _
  | prim op =>
    cases op
    case edit e =>
      simp only [Prog.quote, offer, Offer.atSize, price, e.agrees]
      exact .refl _
    case gate need give =>
      simp [Prog.quote, offer, Offer.atSize, Offer.ofUsage, price, Usage.Le, Demand.Le,
        Demand.ofGate, Loan.Bound.eval] <;> omega
    case loanGate base =>
      simp [Prog.quote, offer, Offer.atSize, Offer.ofUsage, price, Usage.Le, Demand.Le,
        Demand.ofGate, Loan.Bound.eval]
    all_goals exact .refl _
  | seq p q a b =>
    rw [Prog.quote, offer, Offer.seq_at]
    exact Usage.seq_mono a b
  | first _ ih => exact ih
  | branch p q a b =>
    rw [Prog.quote, offer, Offer.join_at]
    exact Usage.join_mono a b
  | loop k p ih =>
    rw [Prog.quote, offer, Offer.times_at]
    exact Usage.times_mono ih k
  | call p ih =>
    rw [Prog.quote, offer, Offer.invoke_at]
    exact Usage.invoke_mono ih

theorem Kind.phi_le (k : Kind) (a : k.denote) : k.measure.phi a ≤ k.measure.size a := by
  induction k with
  | unit | word | saved | writer => exact Nat.le_refl _
  | sealed _ _ ih => exact ih a
  | buffer => exact Buffer.stock a |>.bounded
  | pending => exact Pending.stock a |>.bounded
  | pair _ _ x y => exact Nat.add_le_add (x a.1) (y a.2)
  | sum _ _ x y => cases a with
    | inl v => exact x v
    | inr v => exact y v

end V2.Static
