import V2.ScalarExpr

/-! Fuel for word computations tracks executed work. Scalar instructions
consume steps without issuing refunds, so a prefix can be charged once
before the continuation runs. -/
namespace V2.Scalar.Meter

def Straight (u : Usage) := u.steps.net = (u.steps.peak : Int)

theorem tick (n : Nat) : Straight (.tick n) := by simp [Straight, Usage.tick, Demand.ofGate]

theorem peak_seq {x : Usage} (h : Straight x) (y : Usage) :
    (x.seq y).steps.peak = x.steps.peak + y.steps.peak := by
  simp only [Straight] at h
  simp only [Usage.seq, Demand.seq, h]
  omega

theorem Straight.seq {x y : Usage} (hx : Straight x) (hy : Straight y) : Straight (x.seq y) := by
  unfold Straight
  rw [peak_seq hx]
  simp only [Straight] at hx hy
  simp [Usage.seq, Demand.seq, hx, hy]

def cap (fuel : Nat) (r : α × Usage) : Option (α × Usage) :=
  if r.2.steps.peak ≤ fuel then some r else none

def seq (x : Option (α × Usage)) (k : α → Nat → Nat → Option (β × Usage))
    (s fuel : Nat) : Option (β × Usage) := do
  let (a,u) ← x
  let (b,v) ← k a (u.cells.remaining s) (fuel - u.steps.peak)
  return (b,u.seq v)

theorem seq_spec (x : α × Usage) (k : α → Nat → β × Usage) (s fuel : Nat)
    (h : Straight x.2) :
    seq (cap fuel x) (fun a t n => cap n (k a t)) s fuel = cap fuel (Prog.thenRun x k s) := by
  simp only [seq, cap, Prog.thenRun, peak_seq h]
  split
  · simp; split <;> simp_all <;> omega
  · simp; omega

/-- A loop has a certified fast evaluator. The bound and result are those
of the typed program even when the fast evaluator exits early. -/
structure Runner (α : Type) where
  cost : Usage
  exec : α → Nat → α × Usage
  paid : ∀ a s, (exec a s).2.Le cost
  straight : ∀ a s, Straight (exec a s).2
  within : α → Nat → Nat → Option (α × Usage)
  spec : ∀ a s n, within a s n = cap n (exec a s)

variable {α : Type}

theorem straight_iter (step : α → Nat → α × Usage)
    (ok : ∀ a s, Straight (step a s).2) (n : Nat) (a : α) (s : Nat) :
    Straight (Prog.iter step n a s).2 := by
  induction n generalizing a s with
  | zero => rfl
  | succ _ ih => exact (ok a s).seq (ih _ _)

theorem iter_inactive (step : α → Nat → α × Usage) (a : α)
    (halt : ∀ s, step a s = (a, .zero)) (n s : Nat) :
    Prog.iter step n a s = (a, .zero) := by
  induction n generalizing s with
  | zero => rfl
  | succ _ ih => simp only [Prog.iter, Prog.thenRun, halt, ih, Usage.zero_seq]

/-- Keep this tail-recursive even when the entire loop fits. After a break,
all later guarded visits are the identity at zero cost. -/
def iterWithin (active : α → Bool) (step : α → Nat → Nat → Option (α × Usage)) :
    Nat → α → Nat → Nat → Usage → Option (α × Usage)
  | 0, a, _, _, acc => some (a, acc.seq .zero)
  | n+1, a, s, fuel, acc =>
    if active a then
      match step a s fuel with
      | none => none
      | some (b,u) =>
        iterWithin active step n b (u.cells.remaining s) (fuel - u.steps.peak) (acc.seq u)
    else some (a, acc.seq .zero)

theorem iterWithin_spec (active : α → Bool) (step : α → Nat → α × Usage)
    (meter : α → Nat → Nat → Option (α × Usage))
    (straight : ∀ a s, Straight (step a s).2)
    (inactive : ∀ a, active a = false → ∀ s, step a s = (a, .zero))
    (ok : ∀ a s fuel, meter a s fuel = cap fuel (step a s))
    (n : Nat) (a : α) (s fuel : Nat) (acc : Usage) :
    iterWithin active meter n a s fuel acc =
      (cap fuel (Prog.iter step n a s)).map (fun r => (r.1, acc.seq r.2)) := by
  induction n generalizing a s fuel acc with
  | zero => simp [iterWithin, Prog.iter, cap, Usage.zero, Demand.zero]
  | succ n ih =>
    cases h : active a with
    | false =>
      rw [iter_inactive step a (inactive a h)]
      simp [iterWithin, h, cap, Usage.zero, Demand.zero]
    | true =>
      simp only [iterWithin, h, ite_true, ok, Prog.iter, Prog.thenRun, cap, peak_seq (straight a s)]
      by_cases paid : (step a s).2.steps.peak ≤ fuel
      · simp only [paid, ite_true, ih, cap, Usage.seq_assoc]
        split <;> split <;> first | rfl | omega
      · simp only [paid, ite_false]
        split <;> first | rfl | omega

end V2.Scalar.Meter
