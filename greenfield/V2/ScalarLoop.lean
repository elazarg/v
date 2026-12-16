import V2.ScalarOp

/-! A scalar repeat is a guarded core loop. The executable version stops
when every remaining visit is known to be an identity. -/
namespace V2.Scalar.WordCode

abbrev Edit := Prog Op Frame Frame

def guarded (p : Edit) : Edit := .seq (.prim .active) (.branch p .skip)

private theorem guarded_inactive (p : Edit) (a : Frame) (h : (a.signal == .normal) = false)
    (s : Nat) : (guarded p).run sem a s = (a, .zero) := by
  simp [guarded, Prog.run, sem, choose, h, Prog.thenRun]

/-- Two independent possibilities for starting another visit. A break
is certain only when neither fall-through nor `next` is possible. -/
structure Flow (p : Edit) where
  falls : Bool
  advances : Bool
  possible : ∀ f s, f.signal = .normal →
    let signal := (p.run sem f s).1.signal
    (signal = .normal → falls = true) ∧ (signal = .next → advances = true)

namespace Flow

def normal {p : Edit} (ok : ∀ f s, f.signal = .normal → (p.run sem f s).1.signal = .normal) :
    Flow p := ⟨true, false, fun f s h => ⟨fun _ => rfl, fun bad => by rw [ok f s h] at bad; contradiction⟩⟩

def mark (flag : Signal) : Flow (.prim (.mark flag)) :=
  ⟨flag == .normal, flag == .next, fun _ _ _ =>
    ⟨fun h => beq_iff_eq.mpr h, fun h => beq_iff_eq.mpr h⟩⟩

def seq {p q : Edit} (a : Flow p) (b : Flow q) : Flow (.seq p (guarded q)) where
  falls := a.falls && b.falls
  advances := a.advances || (a.falls && b.advances)
  possible f s h := by
    let r := p.run sem f s
    let space := r.2.cells.remaining s
    have first := a.possible f s h
    change (((guarded q).run sem r.1 space).1.signal = .normal → _) ∧
      (((guarded q).run sem r.1 space).1.signal = .next → _)
    cases e : r.1.signal with
    | normal =>
      have second := b.possible r.1 (Usage.zero.cells.remaining space) e
      have next := first.1 e
      simp only [guarded, Prog.run, sem, Prog.thenRun, choose, e, beq_self_eq_true, ite_true,
        Sum.elim_inl, next, Bool.true_and]
      exact ⟨second.1, fun eq => by simp [second.2 eq]⟩
    | stop =>
      rw [guarded_inactive q r.1 (by simp [e])]
      simp [e]
    | next =>
      rw [guarded_inactive q r.1 (by simp [e])]
      simp [e, first.2 e]

def branch (e : Expr) {p q : Edit} (a : Flow p) (b : Flow q) :
    Flow (.seq (.prim (.test e)) (.branch p q)) where
  falls := a.falls || b.falls
  advances := a.advances || b.advances
  possible f s h := by
    simp only [Prog.run, sem, Prog.thenRun, choose]
    split
    · exact ⟨fun eq => by simp [(a.possible f _ h).1 eq],
        fun eq => by simp [(a.possible f _ h).2 eq]⟩
    · exact ⟨fun eq => by simp [(b.possible f _ h).1 eq],
        fun eq => by simp [(b.possible f _ h).2 eq]⟩

def visits {p : Edit} (a : Flow p) (n : Nat) :=
  if a.falls || a.advances then n else min 1 n

end Flow

def roundBody (p : Edit) := guarded (.seq p (.prim .step))

/-- Tightening an unconditional break to one visit preserves even the
selected-path debit. The loop setup and first decision are still charged. -/
theorem visits_eq (p : Edit) (a : Flow p) (n : Nat) (f : Frame) (s : Nat) :
    Prog.iter ((roundBody p).run sem) n f s =
      Prog.iter ((roundBody p).run sem) (a.visits n) f s := by
  unfold Flow.visits
  split
  · rfl
  rename_i stopped
  cases n with
  | zero => rfl
  | succ n =>
    have done : ((roundBody p).run sem f s).1.signal ≠ .normal := by
      by_cases h : f.signal = .normal
      · have eff := a.possible f (Usage.zero.cells.remaining s) h
        have stop : (p.run sem f (Usage.zero.cells.remaining s)).1.signal = .stop := by
          cases hs : (p.run sem f (Usage.zero.cells.remaining s)).1.signal with
          | normal => simp [eff.1 hs] at stopped
          | next => simp [eff.2 hs] at stopped
          | stop => rfl
        simp [roundBody, guarded, Prog.run, sem, choose, h, Prog.thenRun, stop]
      · rw [roundBody, guarded_inactive _ _ (by simp [h])]
        exact h
    have eq : min 1 (n+1) = 1 := by omega
    rw [eq]
    simp only [Prog.iter, Prog.thenRun]
    rw [Meter.iter_inactive ((roundBody p).run sem) ((roundBody p).run sem f s).1
      (guarded_inactive _ _ (by simp [done]))]

private def trial (n : Nat) (p : Edit) (f : Frame) (s fuel : Nat) :=
  Meter.iterWithin (fun a => a.signal == .normal) (runWithin (roundBody p)) n f s fuel .zero

private theorem trial_spec (n : Nat) (p : Edit) (f : Frame) (s fuel : Nat) :
    trial n p f s fuel = Meter.cap fuel (Prog.iter ((roundBody p).run sem) n f s) := by
  unfold trial
  rw [Meter.iterWithin_spec _ _ _ (straight (roundBody p))
    (guarded_inactive _) (runWithin_spec _)]
  simp

private def trialPrice (n : Nat) (p : Edit) (a : Flow p) : Usage :=
  (Prog.loop (a.visits n) (roundBody p)).quote price

private theorem paid (n : Nat) (p : Edit) (a : Flow p) (f : Frame) (s : Nat) :
    (Prog.iter ((roundBody p).run sem) n f s).2.Le (trialPrice n p a) := by
  rw [visits_eq p a]
  exact Prog.quote_sound priced (.loop (a.visits n) (roundBody p)) f s

private def fast (n : Nat) (p : Edit) (a : Flow p) (f : Frame) (s : Nat) :=
  (trial n p f s (trialPrice n p a).steps.peak).getD (f, .zero)

theorem fast_eq (n : Nat) (p : Edit) (a : Flow p) (f : Frame) (s : Nat) :
    fast n p a f s = Prog.iter ((roundBody p).run sem) n f s := by
  simp only [fast, trial_spec, Meter.cap, (paid n p a f s).1.1, ite_true, Option.getD_some]

def repeatRunner (n : Nat) (p : Edit) (a : Flow p) : Meter.Runner Frame where
  cost := trialPrice n p a
  exec := fast n p a
  paid f s := by rw [fast_eq]; exact paid _ _ _ _ _
  straight f s := by rw [fast_eq]; exact Meter.straight_iter _ (straight _) _ _ _
  within := trial n p
  spec f s fuel := by rw [fast_eq, trial_spec]

def repeatEdit (n : Nat) (p : Edit) (a : Flow p) : Edit :=
  .seq (.tick 2) (.seq (.prim (.repeats (repeatRunner n p a))) (.prim (.mark .normal)))

theorem repeatEdit_eq (n : Nat) (p : Edit) (a : Flow p) (f : Frame) (s : Nat) :
    (repeatEdit n p a).run sem f s =
    (Prog.seq (.tick 2) (.seq (.loop n (roundBody p)) (.prim (.mark .normal)))).run sem f s := by
  simp only [repeatEdit, Prog.run, Prog.thenRun, sem, repeatRunner, fast_eq]

end V2.Scalar.WordCode
