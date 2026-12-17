import Std

/-!
# Peak requirements and signed changes in availability

For every resource the caller supplies a nonnegative balance. A run needs
at least `peak` on entry. At the next admission gate the caller's balance
has decreased by `net`, which can be negative when an owner releases
resources. This algebra records only changes visible to the next gate.
Savings released later need a separate transfer at settlement.
-/

namespace V

structure Demand where
  peak : Nat
  net : Int
  deriving Repr, DecidableEq, Inhabited

namespace Demand

def zero : Demand := ⟨0, 0⟩

def ofGate (need give : Nat) : Demand := ⟨need, (need : Int) - give⟩

def seq (x y : Demand) : Demand :=
  ⟨max x.peak (x.net + y.peak).toNat, x.net + y.net⟩

def join (x y : Demand) : Demand :=
  ⟨max x.peak y.peak, max x.net y.net⟩

def Le (x y : Demand) : Prop := x.peak ≤ y.peak ∧ x.net ≤ y.net

/-- The minimum entry balance can pay the final debit. -/
def Valid (x : Demand) : Prop := x.net ≤ x.peak

def remaining (x : Demand) (fuel : Nat) : Nat := ((fuel : Int) - x.net).toNat

def times (x : Demand) : Nat → Demand
  | 0 => zero
  | n + 1 => x.seq (x.times n)

instance (x y : Demand) : Decidable (x.Le y) := by unfold Le; infer_instance
instance (x : Demand) : Decidable x.Valid := by unfold Valid; infer_instance

variable {x y z w : Demand}

theorem Le.refl (x : Demand) : x.Le x := ⟨Nat.le_refl _, Int.le_refl _⟩

theorem Le.trans (h : x.Le y) (k : y.Le z) : x.Le z :=
  ⟨Nat.le_trans h.1 k.1, Int.le_trans h.2 k.2⟩

theorem seq_mono (h : x.Le y) (k : z.Le w) : (x.seq z).Le (y.seq w) := by
  simp only [Le, seq] at *
  omega

theorem le_join_left (x y : Demand) : x.Le (x.join y) := by
  simp only [Le, join]
  omega

theorem le_join_right (x y : Demand) : y.Le (x.join y) := by
  simp only [Le, join]
  omega

theorem join_le (h : x.Le z) (k : y.Le z) : (x.join y).Le z := by
  simp only [Le, join] at *
  omega

theorem join_mono (h : x.Le y) (k : z.Le w) : (x.join z).Le (y.join w) :=
  join_le (h.trans (le_join_left ..)) (k.trans (le_join_right ..))

theorem seq_assoc (x y z : Demand) : (x.seq y).seq z = x.seq (y.seq z) := by
  simp only [seq, Demand.mk.injEq]
  omega

@[simp] theorem zero_seq (x : Demand) : zero.seq x = x := by
  cases x
  simp [zero, seq]

@[simp] theorem seq_zero (h : x.Valid) : x.seq zero = x := by
  cases x
  simp only [Valid, zero, seq, Demand.mk.injEq] at *
  omega

@[simp] theorem valid_zero : zero.Valid := by decide

@[simp] theorem valid_ofGate (need give : Nat) : (ofGate need give).Valid := by
  simp only [Valid, ofGate]
  omega

theorem Valid.seq (_h : x.Valid) (k : y.Valid) : (x.seq y).Valid := by
  simp only [Valid, Demand.seq] at *
  omega

theorem Valid.join (h : x.Valid) (k : y.Valid) : (x.join y).Valid := by
  simp only [Valid, Demand.join] at *
  omega

/-- Exact translation back to two successive requests and immediate refunds.
    The first refund can exceed the request when a call releases held credits. -/
theorem ofGate_seq (need give next refund : Nat) :
    (ofGate need give).seq (ofGate next refund) =
      ofGate (need + (next - give)) (refund + (give - next)) := by
  simp only [seq, ofGate, Demand.mk.injEq]
  omega

theorem ofGate_remaining {need fuel : Nat} (give : Nat) (admit : need ≤ fuel) :
    (ofGate need give).remaining fuel = fuel - need + give := by
  simp only [remaining, ofGate]
  omega

theorem balance (h : x.Valid) {fuel : Nat} (admit : x.peak ≤ fuel) :
    (x.remaining fuel : Int) + x.net = fuel := by
  simp only [Valid, remaining] at *
  omega

theorem Le.remaining (h : x.Le y) (fuel : Nat) : y.remaining fuel ≤ x.remaining fuel := by
  simp only [Le, Demand.remaining] at *
  omega

/-- Admission can check one aggregate gate or fund each prefix in order. -/
theorem seq_fits (h : x.Valid) (y : Demand) (fuel : Nat) :
    (x.seq y).peak ≤ fuel ↔ x.peak ≤ fuel ∧ y.peak ≤ x.remaining fuel := by
  simp only [Valid, seq, remaining] at *
  omega

theorem remaining_seq (h : x.Valid) {fuel : Nat} (admit : (x.seq y).peak ≤ fuel) :
    (x.seq y).remaining fuel = y.remaining (x.remaining fuel) := by
  simp only [Valid, seq, remaining] at *
  omega

/-- Direct balance replay. Each gate is paid before its refund arrives. -/
def replay : List (Nat × Nat) → Nat → Option Nat
  | [], fuel => some fuel
  | (need, give) :: more, fuel =>
    if need ≤ fuel then replay more (fuel - need + give) else none

def summarize (gates : List (Nat × Nat)) : Demand :=
  gates.foldr (fun (need, give) rest => (ofGate need give).seq rest) zero

/-- The peak of a summary is the least balance funding every gate. The
    summary also predicts the exact end balance for any admitted input. -/
theorem replay_eq (gates : List (Nat × Nat)) (fuel : Nat) :
    replay gates fuel =
      if (summarize gates).peak ≤ fuel then some ((summarize gates).remaining fuel) else none := by
  induction gates generalizing fuel with
  | nil => simp [replay, summarize, zero, remaining]
  | cons gate more ih =>
    obtain ⟨need, give⟩ := gate
    rw [replay]
    change _ = if ((ofGate need give).seq (summarize more)).peak ≤ fuel
      then some (((ofGate need give).seq (summarize more)).remaining fuel) else none
    have valid := valid_ofGate need give
    have iff := seq_fits valid (summarize more) fuel
    by_cases paid : need ≤ fuel
    · rw [ite_eq_left paid, ih, ← ofGate_remaining give paid]
      split <;> rename_i next
      · have ok := iff.mpr ⟨paid, next⟩
        rw [ite_eq_left ok, remaining_seq valid ok]
      · rw [ite_eq_right (fun ok => next (iff.mp ok).2)]
    · rw [ite_eq_right paid, ite_eq_right (fun ok => paid (iff.mp ok).1)]

theorem Valid.times (h : x.Valid) (n : Nat) : (x.times n).Valid := by
  induction n with
  | zero => exact valid_zero
  | succ n ih => exact h.seq ih

theorem times_mono (h : x.Le y) (n : Nat) : (x.times n).Le (y.times n) := by
  induction n with
  | zero => exact Le.refl _
  | succ n ih => exact seq_mono h ih

/-- Only positive debits accumulate into a larger peak on repetition.
    The max also handles an arbitrary intermediate pair before validity
    has been checked. -/
def quote (x : Demand) : Nat → Demand
  | 0 => zero
  | n + 1 => ⟨max x.peak x.net.toNat + x.net.toNat * n, x.net * ((n : Int) + 1)⟩

@[csimp] theorem times_eq_quote : @times = @quote := by
  funext x n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [times, ih]
    cases n with
    | zero => simp [seq, quote, zero]
    | succ n =>
      simp only [seq, quote, Demand.mk.injEq, Nat.mul_succ, Int.natCast_succ, Int.mul_add,
        Int.mul_one]
      by_cases pos : 0 ≤ x.net
      · omega
      · rw [Int.toNat_eq_zero.mpr (show x.net ≤ 0 by omega), Nat.zero_mul]
        omega

end Demand

structure Budget where
  steps : Nat
  cells : Nat
  frames : Nat
  deriving Repr, DecidableEq, Inhabited

structure Usage where
  steps : Demand
  cells : Demand
  frames : Demand
  deriving Repr, DecidableEq, Inhabited

namespace Usage

def zero : Usage := ⟨.zero, .zero, .zero⟩

def seq (x y : Usage) : Usage :=
  ⟨x.steps.seq y.steps, x.cells.seq y.cells, x.frames.seq y.frames⟩

def join (x y : Usage) : Usage :=
  ⟨x.steps.join y.steps, x.cells.join y.cells, x.frames.join y.frames⟩

def Le (x y : Usage) : Prop := x.steps.Le y.steps ∧ x.cells.Le y.cells ∧ x.frames.Le y.frames

def Valid (x : Usage) : Prop := x.steps.Valid ∧ x.cells.Valid ∧ x.frames.Valid

def times (x : Usage) : Nat → Usage
  | 0 => zero
  | n + 1 => x.seq (x.times n)

instance (x y : Usage) : Decidable (x.Le y) := by unfold Le; infer_instance
instance (x : Usage) : Decidable x.Valid := by unfold Valid; infer_instance

variable {x y z w : Usage}

theorem Le.refl (x : Usage) : x.Le x := ⟨.refl _, .refl _, .refl _⟩

theorem Le.trans (h : x.Le y) (k : y.Le z) : x.Le z :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem seq_mono (h : x.Le y) (k : z.Le w) : (x.seq z).Le (y.seq w) :=
  ⟨Demand.seq_mono h.1 k.1, Demand.seq_mono h.2.1 k.2.1, Demand.seq_mono h.2.2 k.2.2⟩

theorem le_join_left (x y : Usage) : x.Le (x.join y) :=
  ⟨Demand.le_join_left .., Demand.le_join_left .., Demand.le_join_left ..⟩

theorem le_join_right (x y : Usage) : y.Le (x.join y) :=
  ⟨Demand.le_join_right .., Demand.le_join_right .., Demand.le_join_right ..⟩

theorem join_le (h : x.Le z) (k : y.Le z) : (x.join y).Le z :=
  ⟨Demand.join_le h.1 k.1, Demand.join_le h.2.1 k.2.1, Demand.join_le h.2.2 k.2.2⟩

theorem join_mono (h : x.Le y) (k : z.Le w) : (x.join z).Le (y.join w) :=
  join_le (h.trans (le_join_left ..)) (k.trans (le_join_right ..))

theorem seq_assoc (x y z : Usage) : (x.seq y).seq z = x.seq (y.seq z) := by
  simp only [seq, Demand.seq_assoc]

@[simp] theorem zero_seq (x : Usage) : zero.seq x = x := by
  simp [seq, zero]

@[simp] theorem seq_zero (h : x.Valid) : x.seq zero = x := by
  simp [seq, zero, Demand.seq_zero h.1, Demand.seq_zero h.2.1, Demand.seq_zero h.2.2]

@[simp] theorem valid_zero : zero.Valid := by decide

theorem Valid.seq (h : x.Valid) (k : y.Valid) : (x.seq y).Valid :=
  ⟨h.1.seq k.1, h.2.1.seq k.2.1, h.2.2.seq k.2.2⟩

theorem Valid.join (h : x.Valid) (k : y.Valid) : (x.join y).Valid :=
  ⟨h.1.join k.1, h.2.1.join k.2.1, h.2.2.join k.2.2⟩

def tick (n : Nat) : Usage := ⟨.ofGate n 0, .zero, .zero⟩

theorem tick_mono {n m : Nat} (h : n ≤ m) : (Usage.tick n).Le (.tick m) :=
  ⟨⟨h, by simp [Usage.tick, Demand.ofGate, h]⟩, .refl _, .refl _⟩

@[simp] theorem tick_zero : tick 0 = zero := rfl

@[simp] theorem tick_seq (m n : Nat) : (tick m).seq (tick n) = tick (m+n) := by
  simp only [tick, seq, Demand.ofGate, Demand.zero, Demand.seq, Usage.mk.injEq, Demand.mk.injEq]
  omega

@[simp] theorem times_tick (m n : Nat) : (tick m).times n = tick (m*n) := by
  induction n with
  | zero => simp [times]
  | succ n ih => rw [times, ih, tick_seq, Nat.mul_succ, Nat.add_comm]

@[simp] theorem valid_tick (n : Nat) : (tick n).Valid :=
  ⟨Demand.valid_ofGate .., Demand.valid_zero, Demand.valid_zero⟩

theorem Valid.times (h : x.Valid) (n : Nat) : (x.times n).Valid := by
  induction n with
  | zero => exact valid_zero
  | succ n ih => exact h.seq ih

theorem times_mono (h : x.Le y) (n : Nat) : (x.times n).Le (y.times n) := by
  induction n with
  | zero => exact Le.refl _
  | succ n ih => exact seq_mono h ih

def quote (x : Usage) (n : Nat) : Usage :=
  ⟨x.steps.quote n, x.cells.quote n, x.frames.quote n⟩

@[csimp] theorem times_eq_quote : @times = @quote := by
  funext x n
  unfold quote
  rw [← Demand.times_eq_quote]
  induction n with
  | zero => rfl
  | succ n ih => rw [times, ih]; rfl

def Fits (u : Usage) (b : Budget) : Prop :=
  u.steps.peak ≤ b.steps ∧ u.cells.peak ≤ b.cells ∧ u.frames.peak ≤ b.frames

instance (u : Usage) (b : Budget) : Decidable (u.Fits b) := by unfold Fits; infer_instance

def remaining (u : Usage) (b : Budget) : Budget :=
  ⟨u.steps.remaining b.steps, u.cells.remaining b.cells, u.frames.remaining b.frames⟩

theorem Fits.mono {u v : Usage} {b : Budget} (h : v.Fits b) (le : u.Le v) : u.Fits b :=
  ⟨Nat.le_trans le.1.1 h.1, Nat.le_trans le.2.1.1 h.2.1, Nat.le_trans le.2.2.1 h.2.2⟩

theorem seq_fits (h : x.Valid) (y : Usage) (b : Budget) :
    (x.seq y).Fits b ↔ x.Fits b ∧ y.Fits (x.remaining b) := by
  simp only [Fits, seq, remaining, Demand.seq_fits h.1, Demand.seq_fits h.2.1,
    Demand.seq_fits h.2.2]
  exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ => ⟨⟨a,c,e⟩, b,d,f⟩, fun ⟨⟨a,c,e⟩, b,d,f⟩ => ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩⟩

theorem remaining_seq (h : x.Valid) {b : Budget} (admit : (x.seq y).Fits b) :
    (x.seq y).remaining b = y.remaining (x.remaining b) := by
  simp only [remaining, seq, Budget.mk.injEq]
  exact ⟨Demand.remaining_seq h.1 admit.1,
    Demand.remaining_seq h.2.1 admit.2.1, Demand.remaining_seq h.2.2 admit.2.2⟩

end Usage
end V
