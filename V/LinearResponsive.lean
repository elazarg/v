import V.LinearContract
import V.PairEquivalence

namespace V.Linear.Code
open Owned

variable {k j : Nat} {A B C : Type} [Footprint A] [Footprint B] [Footprint C]
  [Tagged A] [Tagged B] [Tagged C]

namespace Ready

/-- An implementation can promise a larger sufficient allowance. -/
theorem weaken {f : Code k A B} {r t : Form k} (h : f.Ready r)
    (le : ∀ c xs, r.eval c xs ≤ t.eval c xs) : f.Ready t :=
  fun xs x s space => h xs x s (Nat.le_trans (le _ xs) space)

/-- Split the entry requirement at the actual intermediate footprint.
    A zero continuation requirement is unaffected by fallible growth. -/
theorem splitSpace (r growth t : Form k) (xs : Vector Word k) (x s : Nat)
    (space : (r.thenSpace (fun _ => growth) t).eval (x - 1) xs ≤ s) :
    r.eval (x - 1) xs ≤ s ∧
    (∀ y, y ≤ x + growth.eval (x - 1) xs → t.eval (y - 1) xs ≤ x + s - y) := by
  simp only [Form.thenSpace] at space
  split at space
  · rename_i zero
    exact ⟨space, fun _ _ => Nat.le_trans (Form.eval_le_of_dominated zero _ _) (by simp)⟩
  · have bounds := Nat.max_le.mp (Nat.le_trans (Form.eval_join _ _ _ _) space)
    refine ⟨bounds.1, fun y grown => ?_⟩
    have reserve := bounds.2
    rw [Form.eval_add, Form.eval_after] at reserve
    have := t.mono xs (show y - 1 ≤ x - 1 + growth.eval (x - 1) xs by omega)
    omega

theorem seq {f : Code k A B} {g : Code k B C} {r t : Form k}
    (hf : f.Ready r) (hg : g.Ready t) :
    (f.seq g).Ready (r.thenSpace (fun _ => f.flow.summary.growth) t) := by
  intro xs x s space
  have split := splitSpace r f.flow.summary.growth t xs (cells x) s space
  obtain ⟨u, hu⟩ := hf xs x s split.1
  obtain ⟨v, hv⟩ := hg xs u.val.out (cells x + s - cells u.val.out)
    (split.2 _ u.property.summary.2.2.2.1)
  refine ⟨⟨u.val.seq v.val, u.property.seq v.property⟩, ?_⟩
  intro gate openGate
  change ∀ n, n ≤ u.val.credit.request v.val.need → gate n = .ok () at openGate
  obtain ⟨before, after⟩ := u.val.credit.split_gate openGate
  have left := hu gate before
  have right := hv _ after
  simp only [Code.seq, runNext, left, bind, pure, Except.bind, Except.pure, right]

theorem charge {r : Form k} {f : Code k A B} (hf : f.Ready r) (frames : Nat) (cost : Nat := 1) :
    (f.charge frames cost).Ready r := by
  intro xs x s space
  obtain ⟨u, hu⟩ := hf xs x s space
  refine ⟨⟨u.val.charge frames cost, u.property.charge frames cost⟩, ?_⟩
  intro gate openGate
  have entry := openGate cost (Nat.le_add_right _ _)
  have inner := hu (fun n => gate (cost + n)) fun n le => openGate _ (Nat.add_le_add_left le _)
  simp only [Code.charge, entry, inner]
  rfl

theorem withArgs {r : Form j} {f : Code j A B} (hf : f.Ready r) (args : Vector (Operand k) j) :
    (f.withArgs args).Ready (r.pass args) := by
  intro xs x s space
  obtain ⟨u, hu⟩ := hf (args.map (Operand.read xs)) x s (by simpa using space)
  refine ⟨⟨u.val, u.property.pass⟩, ?_⟩
  intro gate openGate
  simp only [Code.withArgs, hu gate openGate]
  rfl

theorem call {r : Form j} {f : Code j A B} (hf : f.Ready r) (args : Vector (Operand k) j) :
    (f.call args).Ready (r.pass args) :=
  (hf.withArgs args).charge 1

theorem branch {r t : Form k} {f : Code k A C} {g : Code k B C} (hf : f.Ready r) (hg : g.Ready t) :
    (f.branch g).Ready (r.join t) := by
  intro xs x s space
  have le := Nat.max_le.mp (Nat.le_trans (Form.eval_join _ _ _ _) space)
  cases x with
  | inl a =>
    obtain ⟨⟨u, h⟩, hu⟩ := hf xs a s le.1
    refine ⟨⟨⟨u.out, u.need, u.give, u.work, u.peak, u.frames, u.balance, u.fits,
      u.capacity, u.extra, u.bounded⟩, h.left g.flow⟩, ?_⟩
    intro gate openGate
    simp only [Code.branch, hu gate openGate]
    rfl
  | inr b =>
    obtain ⟨⟨v, h⟩, hv⟩ := hg xs b s le.2
    refine ⟨⟨⟨v.out, v.need, v.give, v.work, v.peak, v.frames, v.balance, v.fits,
      v.capacity, v.extra, v.bounded⟩, h.right f.flow⟩, ?_⟩
    intro gate openGate
    simp only [Code.branch, hv gate openGate]
    rfl

variable {a b c d : Port}

/-- Replacing the evidence of coverage leaves progress unchanged when
    execution agrees for every gate, including the always-open one. -/
theorem of_run {r : Form k} {f g : Code k A B} (hf : f.Ready r)
    (same : ∀ xs x s gate, (g.run xs x s gate).map Subtype.val =
      (f.run xs x s gate).map Subtype.val) : g.Ready r := by
  intro xs x s space
  obtain ⟨u, hu⟩ := hf xs x s space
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

theorem link {r : Form j} {p : Body j a b} {spec : Interface j} (hp : p.Ready r)
    (ok : spec.Accepts a b p.flow) (args : Vector (Operand k) j) :
    (spec.link p ok args).Ready (r.pass args) := by
  apply of_run (hp.withArgs args)
  intro xs x s gate
  rw [Interface.run_link]
  simp only [Code.withArgs]
  cases p.run (args.map (Operand.read xs)) x s gate <;> rfl

variable {r t : Form k}

/-- Framing a sibling leaves free storage unchanged. Evaluating the
    requirement on the whole pair can only increase it. -/
theorem first {f : Body k a b} (hf : f.Ready r) :
    (Code.first (c := c) f).Ready r := by
  intro xs ⟨x, y⟩ s space
  have cap : cells x - 1 ≤ cells x + cells y - 1 :=
    Nat.sub_le_sub_right (Nat.le_add_right _ (cells y)) _
  obtain ⟨u, run⟩ := hf xs x s (Nat.le_trans (r.mono xs cap) space)
  obtain ⟨v, done, _, _, _, need, _⟩ :=
    first_preserves f y (run (fun _ => .ok ()) (by simp))
  refine ⟨v, fun gate allow => Eq.trans ?_ done⟩
  rw [need] at allow
  simp only [Code.first, WithResult.discard, WithResult.first, WithResult.ofBody,
    run gate allow, run (fun _ => .ok ()) (by simp)]

theorem second {f : Body k a b} (hf : f.Ready r) :
    (Code.second (c := c) f).Ready r := by
  intro xs ⟨x, y⟩ s space
  have cap : cells y - 1 ≤ cells x + cells y - 1 :=
    Nat.sub_le_sub_right (Nat.le_add_left _ (cells x)) _
  obtain ⟨u, run⟩ := hf xs y s (Nat.le_trans (r.mono xs cap) space)
  obtain ⟨v, done, _, _, _, need, _⟩ :=
    second_preserves f x (run (fun _ => .ok ()) (by simp))
  refine ⟨v, fun gate allow => Eq.trans ?_ done⟩
  rw [need] at allow
  simp only [Code.second, WithResult.discard, WithResult.second, WithResult.ofBody,
    run gate allow, run (fun _ => .ok ()) (by simp)]

theorem together {f : Body k a c} {g : Body k b d} (hf : f.Ready r) (hg : g.Ready t) :
    (Code.together f g).Ready (r.thenSpace (fun _ => (Code.first (c := b) f).flow.summary.growth) t) :=
  of_run (hf.first.seq hg.second) (run_together f g)

end Ready

namespace Responsive

theorem seq {f : Code k A B} {g : Code k B C} (hf : f.Responsive) (hg : g.Responsive) :
    (f.seq g).Responsive := by
  apply ((Ready.ofResponsive hf).seq (.ofResponsive hg)).responsive
  rw [Form.thenSpace_zero]
  simp [Form.dominated, Form.const]

theorem charge {f : Code k A B} (hf : f.Responsive) (frames : Nat) (cost : Nat := 1) :
    (f.charge frames cost).Responsive :=
  fun xs x s => ((Ready.ofResponsive hf).charge frames cost) xs x s (by simp)

theorem withArgs {f : Code j A B} (hf : f.Responsive) (args : Vector (Operand k) j) :
    (f.withArgs args).Responsive :=
  fun xs x s => ((Ready.ofResponsive hf).withArgs args) xs x s (by simp)

theorem call {f : Code j A B} (hf : f.Responsive) (args : Vector (Operand k) j) :
    (f.call args).Responsive :=
  (hf.withArgs args).charge 1

theorem branch {f : Code k A C} {g : Code k B C} (hf : f.Responsive) (hg : g.Responsive) :
    (f.branch g).Responsive := by
  apply ((Ready.ofResponsive hf).branch (.ofResponsive hg)).responsive
  simp [Form.dominated, Form.const, Form.join]

variable {a b c d : Port}

theorem of_run {f g : Code k A B} (hf : f.Responsive)
    (same : ∀ xs x s gate, (g.run xs x s gate).map Subtype.val =
      (f.run xs x s gate).map Subtype.val) : g.Responsive :=
  fun xs x s => ((Ready.ofResponsive hf).of_run same) xs x s (by simp)

theorem link {p : Body j a b} {spec : Interface j} (hp : p.Responsive)
    (ok : spec.Accepts a b p.flow) (args : Vector (Operand k) j) :
    (spec.link p ok args).Responsive :=
  fun xs x s => ((Ready.ofResponsive hp).link ok args) xs x s (by simp)

theorem first {f : Body k a b} (hf : f.Responsive) :
    (Code.first (c := c) f).Responsive :=
  fun xs x s => (Ready.ofResponsive hf).first xs x s (by simp)

theorem second {f : Body k a b} (hf : f.Responsive) :
    (Code.second (c := c) f).Responsive :=
  fun xs x s => (Ready.ofResponsive hf).second xs x s (by simp)

theorem paired {f : Body k a c} {g : Body k b d} (hf : f.Responsive) (hg : g.Responsive) :
    (Code.paired f g).Responsive :=
  of_run (hf.first.seq hg.second) (run_paired f g)

theorem together {f : Body k a c} {g : Body k b d} (hf : f.Responsive) (hg : g.Responsive) :
    (Code.together f g).Responsive :=
  of_run (hf.first.seq hg.second) (run_together f g)

end Responsive
end V.Linear.Code
