import V.Stream.Model

/-! The emission and work bounds hold for every branch and every initial frame.
Each loop multiplies the price of one iteration by a bound on its visit count. -/
namespace V.Stream
open Scalar

abbrev Code := Prog Op Frame Frame

def Valid (p : Code) (work count : Nat) : Prop := ∀ f s,
  let r := p.run sem f s
  r.2.Le (.tick work) ∧ r.1.output.length ≤ f.output.length + count

private theorem step_output (a : Act) (f : Frame) :
    (a.apply f).output.length = f.output.length + a.count := by
  cases a with
  | advance scan =>
    simp only [Act.apply, Act.count, Nat.add_zero, Scan.advance]
    split
    · cases scan <;> simp [Frame.write]
      split <;> rfl
    · rfl
  | _ => simp [Act.apply, Act.count, Frame.write]

private theorem test_output (g : Test) (rs : Readers) (f : Frame) :
    ((g.choose rs f).elim id id).output = f.output := by
  cases g <;> simp only [Test.choose] <;> split <;> rfl

namespace Valid

variable {p q : Code} {u v c d : Nat}

theorem step (a : Act) : Valid (.prim (.step a)) a.cost a.count := by
  intro f _
  exact ⟨.refl _, Nat.le_of_eq (step_output a f)⟩

theorem seq (hp : Valid p u c) (hq : Valid q v d) : Valid (.seq p q) (u+v) (c+d) := by
  intro f s
  simp only [Prog.run, Prog.thenRun]
  have h := hp f s
  have k := hq (p.run sem f s).1 ((p.run sem f s).2.cells.remaining s)
  constructor
  · rw [← Usage.tick_seq]
    exact Usage.seq_mono h.1 k.1
  · rw [← Nat.add_assoc]
    exact Nat.le_trans k.2 (Nat.add_le_add_right h.2 _)

theorem weaken (hp : Valid p u c) (hu : u ≤ v) (hc : c ≤ d) : Valid p v d := by
  intro f s
  have hh := hp f s
  refine ⟨hh.1.trans ?_, Nat.le_trans hh.2 (Nat.add_le_add_left hc _)⟩
  exact ⟨⟨hu, by simp [Usage.tick, Demand.ofGate, hu]⟩, .refl _, .refl _⟩

theorem loop (hp : Valid p u c) (n : Nat) : Valid (.loop n p) (n*u) (n*c) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact fun _ _ => ⟨.refl _, Nat.le_refl _⟩
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm _ u, Nat.add_comm _ c]
    exact fun f s => (hp.seq ih) f s

theorem branch (rs : Readers) (g : Test) (hp : Valid p u c) (hq : Valid q v d) :
    Valid (.seq (.prim (.test rs g)) (.branch p q)) (g.cost + max u v) (0 + max c d) := by
  intro f s
  have ht := test_output g rs f
  simp only [Prog.run, Prog.thenRun, sem, Nat.zero_add]
  rw [← Usage.tick_seq]
  cases he : g.choose rs f with
  | inl a =>
    rw [he] at ht
    change a.output = f.output at ht
    have k := hp.weaken (Nat.le_max_left u v) (Nat.le_max_left c d) a
      ((Usage.tick g.cost).cells.remaining s)
    rw [← ht]
    exact ⟨Usage.seq_mono (.refl _) k.1, k.2⟩
  | inr b =>
    rw [he] at ht
    change b.output = f.output at ht
    have k := hq.weaken (Nat.le_max_right u v) (Nat.le_max_right c d) b
      ((Usage.tick g.cost).cells.remaining s)
    rw [← ht]
    exact ⟨Usage.seq_mono (.refl _) k.1, k.2⟩

end Valid

theorem Block.valid (b : Block) (rs : Readers) (n : Nat)
    (h : ∀ xs ∈ rs, xs.length ≤ n) :
    Valid (b.code rs) ((b.bound true).eval n) ((b.bound false).eval n) := by
  have constant : ∀ k, (Formula.lit k).eval n = k := by simp [Formula.lit, Formula.eval]
  induction b with
  | skip =>
    simp only [bound, constant]
    exact fun _ _ => ⟨.refl _, Nat.le_refl _⟩
  | step a =>
    simp only [bound, constant]
    exact Valid.step a
  | seq _ _ ih ik => exact ih.seq ik
  | branch g _ _ ih ik =>
    simp only [bound, Formula.eval, constant]
    exact Valid.branch rs g ih ik
  | scan s _ ih =>
    simp only [bound, Formula.eval, constant]
    have le := s.visits_le rs n h
    have loopOK := ((Valid.step (.advance s)).seq ih).loop (s.visits rs)
    have full := loopOK.weaken (Nat.mul_le_mul_right _ le) (Nat.mul_le_mul_right _ le)
    exact (Valid.step (.enter (s.inputs rs))).seq (full.seq (Valid.step .leave))

theorem Func.work_bounded (f : Func) (readers : Readers) (args : List Word) (n : Nat)
    (h : ∀ xs ∈ readers, xs.length ≤ n) :
    (f.pass readers args).2.Le (.tick (f.cost n)) :=
  (f.body.valid readers n h (f.start readers args) 0).1.trans
    (Usage.tick_mono (by simpa only [Func.cost, Formula.bound_eval] using f.work.valid n))

theorem Func.bounded (f : Func) (readers : Readers) (args : List Word) (n : Nat)
    (h : ∀ xs ∈ readers, xs.length ≤ n) : (f.run readers args).1.length ≤ f.width n := by
  have hlen := (f.body.valid readers n h (f.start readers args) 0).2
  refine Nat.le_trans ?_ (f.output.valid n)
  simpa only [run, pass, start, Formula.bound_eval, List.length_reverse, List.length_nil,
    Nat.zero_add] using hlen

end V.Stream
