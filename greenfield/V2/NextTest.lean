import V2.Resume
import V2.Threshold
import V2.Scope

/-!
# Checking the next call without consuming its handle

At elaboration we invert the public bill once. At run time the test
reads the owner's size, compares it with one constant and branches.
The same owner, including its credits, reaches either continuation.
-/
namespace V2.Named
open Static Store

private def testSize (k : Kind) (limit : Nat) : Code k (.sum k k) :=
  .seq (.tick 4) (observedEdit (a := k) (b := .sum k k)
    (fun h => if k.measure.size h < limit then .inl h else .inr h)
    (by intro h; by_cases ok : k.measure.size h < limit <;> simp only [ok, ↓reduceIte] <;> rfl)
    (fun m => [.inl m, .inr m])
    (by
      intro h root m known
      by_cases ok : k.measure.size h < limit <;> simp only [ok, ↓reduceIte]
      · exact ⟨.inl m, by simp, known⟩
      · exact ⟨.inr m, by simp, known⟩))

def Next.test {k : Kind} (c : Next k) (limits : Budget) : Code k (.sum k k) :=
  testSize k (c.signature.bill.threshold limits)

theorem Next.test_run {k : Kind} (c : Next k) (limits : Budget) (h : k.denote) (s : Nat) :
    ((c.test limits).code.run sem h s) =
      (if (c.budget h).steps ≤ limits.steps ∧ (c.budget h).cells ≤ limits.cells ∧
          (c.budget h).frames ≤ limits.frames then Sum.inl h else Sum.inr h, Usage.tick 4) := by
  simp only [test, testSize, observedEdit, liftEdit, Block.seq, Block.tick, Block.prim, Block.leaf,
    Prog.run, Prog.thenRun, sem, Bill.threshold_iff, budget]
  rfl

def Next.inspect {k : Kind} (c : Next k) (limits : Budget) (xs : Fields) (key : String) :
    Except String (Code (layout xs) (.sum (layout xs) (layout xs))) := do
  let p ← pick key k xs
  return .seq p.take (.seq (.first (c.test limits)) (.seq .dist
    (.branch (.seq p.put .inl) (.seq p.put .inr))))

end V2.Named
