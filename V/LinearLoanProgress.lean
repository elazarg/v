import V.LinearLoan
import V.LinearScopeProgress
import V.LinearStreamLoan
import V.LinearCommit

namespace V.Linear.Code
open Owned

variable {k j : Nat}

namespace Responsive

theorem borrowStream (f : Borrow.StreamFn)
    (cert : Borrow.Stream.Admission f.decl f.plan f.limit f.markers f.emits f.depth f.run)
    (checked : f.admission = some cert)
    (markers : f.markers = 0) (emits : f.emits = [1])
    (args : Vector (Operand k) f.decl.params.length) (price : Time k)
    (sound : ∀ n xs, f.bound.eval n ≤ price.eval n xs) :
    (Code.borrowStream f cert checked markers emits args price sound).Responsive := by
  intro xs pair s
  obtain ⟨u, run, need, _⟩ := borrowStream_receipt f cert checked markers emits args price sound
    xs pair.1 pair.2 s (fun _ => .ok ()) rfl
  refine ⟨u, fun gate allow => ?_⟩
  have pass := allow _ (Nat.le_of_eq need.symm)
  exact Eq.trans (by simp only [Code.borrowStream]; erw [pass]; rfl) run

theorem borrowCommit (f : Borrow.StreamFn)
    (cert : Borrow.Stream.Commit f.decl f.plan f.limit f.markers f.emits f.depth f.run)
    (args : Vector (Operand k) f.decl.params.length) (price : Time k)
    (sound : ∀ n xs, f.bound.eval n ≤ price.eval n xs) :
    (Code.borrowCommit f cert args price sound).Responsive := by
  intro xs buffers s
  obtain ⟨u, run, need, _⟩ := borrowCommit_receipt f cert args price sound
    xs buffers.1 buffers.2.1 buffers.2.2 s (fun _ => .ok ()) rfl
  refine ⟨u, fun gate allow => ?_⟩
  have pass := allow _ (Nat.le_of_eq need.symm)
  exact Eq.trans (by simp only [Code.borrowCommit]; erw [pass]; rfl) run

end Responsive
end V.Linear.Code
