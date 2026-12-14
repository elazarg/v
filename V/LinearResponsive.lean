import V.LinearContract
import V.PairEquivalence

namespace V.Linear.Code
open Owned

variable {k j : Nat} {A B C : Type} [Footprint A] [Footprint B] [Footprint C]
  [Tagged A] [Tagged B] [Tagged C]

/-- The receipt depends on the arguments, owner and available storage.
    Any gate admitting all requests up to its grant produces that receipt. -/
def Responsive (f : Code k A B) : Prop :=
  ∀ (xs : Vector Word k) (x : A) (s : Nat),
    ∃ r : {r : Receipt x B s // f.flow.Covers xs r},
      ∀ gate : Nat → Except String Unit,
        (∀ n, n ≤ r.val.need → gate n = .ok ()) → f.run xs x s gate = .ok r

namespace Responsive

theorem seq {f : Code k A B} {g : Code k B C} (hf : f.Responsive) (hg : g.Responsive) :
    (f.seq g).Responsive := by
  intro xs x s
  obtain ⟨u, hu⟩ := hf xs x s
  obtain ⟨v, hv⟩ := hg xs u.val.out (cells x + s - cells u.val.out)
  refine ⟨⟨u.val.seq v.val, u.property.seq v.property⟩, ?_⟩
  intro gate openGate
  change ∀ n, n ≤ u.val.credit.request v.val.need → gate n = .ok () at openGate
  have left := hu gate fun n le => openGate n (Nat.le_trans le (Nat.le_add_right _ _))
  have right := hv (fun n => gate (u.val.credit.request n)) fun n le =>
    openGate _ (Nat.add_le_add_left (Nat.sub_le_sub_right le _) _)
  simp only [Code.seq, runNext, left, bind, pure, Except.bind, Except.pure, right]

theorem charge {f : Code k A B} (hf : f.Responsive) (frames : Nat) (cost : Nat := 1) :
    (f.charge frames cost).Responsive := by
  intro xs x s
  obtain ⟨u, hu⟩ := hf xs x s
  refine ⟨⟨u.val.charge frames cost, u.property.charge frames cost⟩, ?_⟩
  intro gate openGate
  have entry := openGate cost (Nat.le_add_right _ _)
  have inner := hu (fun n => gate (cost + n)) fun n le => openGate _ (Nat.add_le_add_left le _)
  simp only [Code.charge, entry, inner]
  rfl

theorem withArgs {f : Code j A B} (hf : f.Responsive) (args : Vector (Operand k) j) :
    (f.withArgs args).Responsive := by
  intro xs x s
  obtain ⟨u, hu⟩ := hf (args.map (Operand.read xs)) x s
  refine ⟨⟨u.val, u.property.pass⟩, ?_⟩
  intro gate openGate
  simp only [Code.withArgs, hu gate openGate]
  rfl

theorem call {f : Code j A B} (hf : f.Responsive) (args : Vector (Operand k) j) :
    (f.call args).Responsive :=
  (hf.withArgs args).charge 1

theorem branch {f : Code k A C} {g : Code k B C} (hf : f.Responsive) (hg : g.Responsive) :
    (f.branch g).Responsive := by
  intro xs x s
  cases x with
  | inl a =>
    obtain ⟨⟨u, h⟩, hu⟩ := hf xs a s
    refine ⟨⟨⟨u.out, u.need, u.give, u.work, u.peak, u.frames, u.balance, u.fits,
      u.capacity, u.extra, u.bounded⟩, h.left g.flow⟩, ?_⟩
    intro gate openGate
    simp only [Code.branch, hu gate openGate]
    rfl
  | inr b =>
    obtain ⟨⟨v, h⟩, hv⟩ := hg xs b s
    refine ⟨⟨⟨v.out, v.need, v.give, v.work, v.peak, v.frames, v.balance, v.fits,
      v.capacity, v.extra, v.bounded⟩, h.right f.flow⟩, ?_⟩
    intro gate openGate
    simp only [Code.branch, hv gate openGate]
    rfl

variable {a b c d : Port}

theorem first {f : Body k a b} (hf : f.Responsive) :
    (Code.first (c := c) f).Responsive := by
  intro xs pair s
  obtain ⟨u, hu⟩ := hf xs pair.1 s
  obtain ⟨v, run, _, _, _, need, _⟩ := first_preserves f pair.2 (hu (fun _ => .ok ()) (by simp))
  refine ⟨v, ?_⟩
  intro gate openGate
  rw [need] at openGate
  refine Eq.trans ?_ run
  simp only [Code.first, WithResult.discard, WithResult.first, WithResult.ofBody,
    hu gate openGate, hu (fun _ => .ok ()) (by simp)]
  rfl

theorem second {f : Body k a b} (hf : f.Responsive) :
    (Code.second (c := c) f).Responsive := by
  intro xs pair s
  obtain ⟨u, hu⟩ := hf xs pair.2 s
  obtain ⟨v, run, _, _, _, need, _⟩ := second_preserves f pair.1 (hu (fun _ => .ok ()) (by simp))
  refine ⟨v, ?_⟩
  intro gate openGate
  rw [need] at openGate
  refine Eq.trans ?_ run
  simp only [Code.second, WithResult.discard, WithResult.second, WithResult.ofBody,
    hu gate openGate, hu (fun _ => .ok ()) (by simp)]
  rfl

/-- Replacing the evidence of coverage leaves progress unchanged when
    execution agrees for every gate, including the always-open one. -/
theorem of_run {f g : Code k A B} (hf : f.Responsive)
    (same : ∀ xs x s gate, (g.run xs x s gate).map Subtype.val =
      (f.run xs x s gate).map Subtype.val) : g.Responsive := by
  intro xs x s
  obtain ⟨u, hu⟩ := hf xs x s
  have success (gate) (h : ∀ n, n ≤ u.val.need → gate n = .ok ()) :
      ∃ v, g.run xs x s gate = .ok v ∧ v.val = u.val := by
    have eq := same xs x s gate
    rw [hu gate h] at eq
    cases hv : g.run xs x s gate with
    | error msg => rw [hv] at eq; contradiction
    | ok v =>
      rw [hv] at eq
      exact ⟨v, rfl, Except.ok.inj eq⟩
  obtain ⟨v, _, eq⟩ := success (fun _ => .ok ()) (by simp)
  refine ⟨v, ?_⟩
  intro gate openGate
  rw [eq] at openGate
  obtain ⟨w, hw, ew⟩ := success gate openGate
  rw [hw, Subtype.ext (ew.trans eq.symm)]

theorem link {p : Body j a b} {spec : Interface j} (hp : p.Responsive)
    (ok : spec.Accepts a b p.flow) (args : Vector (Operand k) j) :
    (spec.link p ok args).Responsive := by
  apply of_run (hp.withArgs args)
  intro xs x s gate
  rw [Interface.run_link]
  simp only [Code.withArgs]
  cases p.run (args.map (Operand.read xs)) x s gate <;> rfl

theorem paired {f : Body k a c} {g : Body k b d} (hf : f.Responsive) (hg : g.Responsive) :
    (Code.paired f g).Responsive :=
  of_run (hf.first.seq hg.second) (run_paired f g)

theorem together {f : Body k a c} {g : Body k b d} (hf : f.Responsive) (hg : g.Responsive) :
    (Code.together f g).Responsive :=
  of_run (hf.first.seq hg.second) (run_together f g)

end Responsive
end V.Linear.Code
