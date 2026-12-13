import V.Machine

namespace V.Code

/-- A uniform bound on additional simultaneous call frames. -/
def depth : Code → Nat
  | .skip | .inc | .dec => 0
  | .seq a b | .ifZero a b => max a.depth b.depth
  | .call body => body.depth + 1
  | .repeatN body => body.depth

/-- Execute with the given number of free call frames. A call reserves a frame
for its body. The caller's capacity is available again when the body returns. -/
def runStack : Code → Nat → Nat → Action
  | .skip, _, _ => .nop
  | .inc, _, _ => .tick Nat.succ
  | .dec, _, _ => .tick Nat.pred
  | .seq a b, n, frames => .seq (a.runStack n frames) (b.runStack n frames)
  | .call _, _, 0 => fun _ _ => none
  | .call body, n, frames + 1 => .seq (.tick id) (body.runStack n frames)
  | .repeatN body, n, frames =>
    .seq (.tick id) (.loop (.seq (.tick id) (body.runStack n frames)) n)
  | .ifZero z p, n, frames =>
    .seq (.tick id) (.branch (z.runStack n frames) (p.runStack n frames))

theorem runStack_eq {c : Code} {n frames : Nat} (h : c.depth ≤ frames) :
    c.runStack n frames = c.run n := by
  induction c generalizing frames with
  | skip => rfl
  | inc => rfl
  | dec => rfl
  | seq a b ha hb =>
    have bounds := Nat.max_le.mp h
    simp only [runStack, run, ha bounds.1, hb bounds.2]
  | call body ih =>
    have bound : body.depth + 1 ≤ frames := h
    cases frames with
    | zero => omega
    | succ frames =>
      have bodyBound : body.depth ≤ frames := by omega
      simp only [runStack, run, ih bodyBound]
  | repeatN body ih =>
    simp only [runStack, run, ih (show body.depth ≤ frames from h)]
  | ifZero z p hz hp =>
    have bounds := Nat.max_le.mp h
    simp only [runStack, run, hz bounds.1, hp bounds.2]

end V.Code

namespace V

/-- Restricting the stack can remove successful executions. It cannot introduce
    a different value or residual fuel on a path that still succeeds. -/
private def Sim (a b : Action) : Prop :=
  ∀ x k result, a x k = some result → b x k = some result

private theorem Sim.refl (a : Action) : Sim a a := fun _ _ _ h => h

private theorem Sim.seq {a a' b b' : Action} (ha : Sim a a') (hb : Sim b b') :
    Sim (a.seq b) (a'.seq b') := by
  intro x k r h
  cases hx : a x k with
  | none => simp [Action.seq, hx] at h
  | some p =>
    simp only [Action.seq, hx, ha x k p hx] at h ⊢
    exact hb _ _ _ h

private theorem Sim.loop {a b : Action} (h : Sim a b) (n : Nat) :
    Sim (a.loop n) (b.loop n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact h.seq ih

theorem Code.runStack_success {c : Code} {n frames x k : Nat} {r : Nat × Nat}
    (h : c.runStack n frames x k = some r) : c.run n x k = some r := by
  suffices hs : Sim (c.runStack n frames) (c.run n) from hs _ _ _ h
  clear h
  induction c generalizing frames with
  | skip | inc | dec => exact .refl _
  | seq _ _ ha hb => exact Sim.seq (@ha frames) (@hb frames)
  | call a ih =>
    cases frames with
    | zero => intro _ _ _ h; contradiction
    | succ i => exact (Sim.refl _).seq (@ih i)
  | repeatN a ih =>
    exact (Sim.refl _).seq (((Sim.refl _).seq (@ih frames)).loop n)
  | ifZero _ _ ha hb =>
    apply Sim.seq (Sim.refl _)
    intro y fuel result
    by_cases hy : y = 0
    · simpa only [Action.branch, hy, ↓reduceIte] using @ha frames y fuel result
    · simpa only [Action.branch, hy, ↓reduceIte] using @hb frames y fuel result

end V
