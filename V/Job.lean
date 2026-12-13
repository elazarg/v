import V.Hoare

namespace V

/-- A job owns its entry point, arguments, and private fuel. Frame capacity is
supplied by the dispatcher and can be reused after the job returns. -/
structure Job where
  entry : Entry
  n : Nat
  x : Nat
  fuel : Nat

namespace Job

def required (j : Job) : Nat := j.entry.bound.eval j.n j.x

structure Outcome (j : Job) where
  result : Nat
  left : Nat
  accounted : left + j.entry.code.work j.n j.x = j.fuel
  correct : result = j.entry.code.effect j.n j.x

private theorem run_eq (j : Job) (frames : Nat)
    (hf : j.required ≤ j.fuel) (hs : j.entry.frames ≤ frames) :
    j.entry.code.runStack j.n frames j.x j.fuel =
      some (j.entry.code.effect j.n j.x, j.fuel - j.entry.code.work j.n j.x) := by
  have enough := Nat.le_trans (j.entry.sound j.n j.x).1 hf
  rw [Code.runStack_eq (Nat.le_trans j.entry.safe hs), j.entry.code.run_exact j.n j.x,
    ite_eq_left enough]

/-- Execute the bounded runner once. Accounting and the impossible failure
branch are justified by proofs, so the executable never recomputes the work
or the register effect. -/
def dispatch (j : Job) (frames : Nat) (hf : j.required ≤ j.fuel)
    (hs : j.entry.frames ≤ frames) : Outcome j :=
  match h : j.entry.code.runStack j.n frames j.x j.fuel with
  | some (result, left) =>
    ⟨result, left, by
      rw [j.run_eq frames hf hs] at h
      cases h
      exact Nat.sub_add_cancel (Nat.le_trans (j.entry.sound j.n j.x).1 hf), by
      rw [j.run_eq frames hf hs] at h
      cases h
      rfl⟩
  | none => False.elim (by rw [j.run_eq frames hf hs] at h; contradiction)

/-- Any certified receipt for the job also accounts for its returned fuel. -/
theorem Outcome.receipt {j : Job} (out : Outcome j) (r : Receipt j.entry.code) :
    out.left + r.cost.eval j.n out.result = j.fuel := by
  rw [out.correct, ← r.exactCost]
  exact out.accounted

theorem dispatch_succeeds (j : Job) (frames : Nat) (hf : j.required ≤ j.fuel)
    (hs : j.entry.frames ≤ frames) :
    let out := j.dispatch frames hf hs
    j.entry.code.runStack j.n frames j.x j.fuel = some (out.result, out.left) ∧
      j.fuel - j.required ≤ out.left := by
  intro out
  have sound := (j.entry.sound j.n j.x).1
  have left_eq : j.fuel - j.entry.code.work j.n j.x = out.left := by
    have accounted := out.accounted
    omega
  refine ⟨?_, ?_⟩
  · rw [j.run_eq frames hf hs, out.correct, left_eq]
  · exact left_eq ▸ Nat.sub_le_sub_left sound j.fuel

end Job
end V
