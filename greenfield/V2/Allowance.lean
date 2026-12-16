import V2.Offer

/-!
# Resource allowances for open calls

A provider can reduce both the required size limit and the price at every
size. The componentwise order is preserved by each program constructor.
-/
namespace V2.Static

structure Allowance where
  growth : Nat
  plan : Offer
  deriving Repr

namespace Allowance

def seq (x y : Allowance) : Allowance :=
  ⟨x.growth + y.growth, x.plan.seq y.plan⟩

def join (x y : Allowance) : Allowance :=
  ⟨max x.growth y.growth, x.plan.join y.plan⟩

def times (x : Allowance) (n : Nat) : Allowance :=
  ⟨n * x.growth, x.plan.times n⟩

def invoke (x : Allowance) : Allowance :=
  ⟨x.growth, x.plan.invoke⟩

def Le (x y : Allowance) : Prop :=
  x.growth ≤ y.growth ∧ ∀ n, (x.plan.atSize n).Le (y.plan.atSize n)

variable {x y z w : Allowance}

theorem Le.refl (x : Allowance) : x.Le x :=
  ⟨Nat.le_refl _, fun _ => .refl _⟩

theorem Le.trans (h : x.Le y) (k : y.Le z) : x.Le z :=
  ⟨Nat.le_trans h.1 k.1, fun n => (h.2 n).trans (k.2 n)⟩

theorem Le.seq (h : x.Le y) (k : z.Le w) : (x.seq z).Le (y.seq w) := by
  refine ⟨Nat.add_le_add h.1 k.1, fun n => ?_⟩
  simp only [Allowance.seq, Offer.seq_at]
  exact Usage.seq_mono (h.2 n) (k.2 n)

theorem Le.join (h : x.Le y) (k : z.Le w) : (x.join z).Le (y.join w) := by
  refine ⟨Nat.max_le.mpr
    ⟨Nat.le_trans h.1 (Nat.le_max_left ..), Nat.le_trans k.1 (Nat.le_max_right ..)⟩, fun n => ?_⟩
  simp only [Allowance.join, Offer.join_at]
  exact Usage.join_mono (h.2 n) (k.2 n)

theorem Le.times (h : x.Le y) (n : Nat) : (x.times n).Le (y.times n) := by
  refine ⟨Nat.mul_le_mul_left n h.1, fun m => ?_⟩
  simp only [Allowance.times, Offer.times_at]
  exact Usage.times_mono (h.2 m) n

theorem Le.invoke (h : x.Le y) : x.invoke.Le y.invoke := by
  refine ⟨h.1, fun n => ?_⟩
  simp only [Allowance.invoke, Offer.invoke_at]
  exact Usage.invoke_mono (h.2 n)

end Allowance

private theorem times_nonpos {x : Demand} (h : x.net ≤ 0) (n : Nat) :
    (x.times n).net ≤ 0 := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    simp only [Demand.times, Demand.seq]
    omega

/-- A public contract can charge its full cell peak at return while
promising that the callee retains no frame. -/
theorem offer_net (p : Prog Store.Op α β) :
    (offer p).cells.net ≤ ((offer p).cells.peak : Int) ∧ (offer p).frames.net ≤ 0 := by
  induction p with
  | skip | tick | unit | ununit | inl | inr | swap | dist | assoc =>
    exact ⟨Demand.valid_zero, Int.le_refl _⟩
  | prim op =>
    cases op <;> simp [offer, Offer.ofUsage, price, Store.allocate, Store.release,
      Usage.tick, Usage.zero, Demand.zero, Demand.ofGate]
  | seq p q a b =>
    simp only [offer, Offer.seq]
    exact ⟨Demand.Valid.seq a.1 b.1, by simp only [Demand.seq]; omega⟩
  | first _ ih => exact ih
  | branch p q a b =>
    simp only [offer, Offer.join]
    exact ⟨Demand.Valid.join a.1 b.1, by simp only [Demand.join]; omega⟩
  | loop k p ih =>
    simp only [offer, Offer.times]
    exact ⟨Demand.Valid.times ih.1 k, times_nonpos ih.2 k⟩
  | call _ ih => exact ih

end V2.Static
