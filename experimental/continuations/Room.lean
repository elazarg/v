import V.OwnerObservations

/- Standalone check. No V library or test target imports this file. -/
namespace V.Experiment
open Owned

private def Ready (b : Buffer) (count free : Nat) : Prop :=
  ∃ p, ((reserve count).run b free).out = .inl p

private def small (x : Word) : Buffer := ⟨#[x], 1, by simp⟩
private def large (x : Word) : Buffer := ⟨#[x], 2, by simp⟩

/-- Swapping the capacities preserves every single readiness answer at four
    free cells. One unrelated live cell then distinguishes the same owners. -/
example (x : Word) :
    (∀ n, Ready (small x) n 4 ↔ Ready (large x) n 4) ∧
    Ready (small x) 2 3 ∧ ¬ Ready (large x) 2 3 := by
  simp [Ready, reserve_ready_iff, Linear.available, cells, small, large]

end V.Experiment
