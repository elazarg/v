import V.ArrayChecker

namespace V.Borrow.Indexed

variable {k n : Nat}

/-- Swap the two endpoints of the still untouched interval. -/
def mirrorSwap : Block k 2 :=
  .swap ⟨1, fun i => ⟨i.val, by omega⟩⟩
    ⟨5, fun {n} i => ⟨n - 1 - i.val, by omega⟩⟩

/-- After i swaps, both ends have their final values. The unvisited
    middle retains its input, including the center of an odd buffer. -/
theorem mirror_scan (s : State k n) : (mirrorSwap.scan s).1.data = s.data.reverse := by
  let P := fun i (t : State k n) => ∀ j (hj : j < n),
    t.data[j] = if j < i ∨ n - 1 - j < i then s.data[n - 1 - j]'(by omega) else s.data[j]
  have advance (i : Fin (n / 2)) (t : State k n) (h : P i.val t) : P (i.val + 1) (mirrorSwap.run i t).val := by
    intro j hj
    unfold P at h
    simp only [mirrorSwap, Action.swap, Timed.full, Vector.getElem_swap, h]
    repeat' first | rfl | split | (congr 1; omega) | omega
  have done := mirrorSwap.invariant P advance s (by simp [P])
  apply Vector.ext
  intro j hj
  unfold P at done
  rw [done j hj, Vector.getElem_reverse]
  split <;> first | rfl | (congr 1; omega)

/-- The source AST of the indexed example. -/
def reverseCapture : ArrayFn where
  name := "reverseCapture"
  array := "capture"
  params := []
  budget := none
  body := [.indexed "pair" "capture" 2 [
    .swap "capture" (.var "pair") "capture"
      (.sub (.sub (.length "capture") (.lit 1)) (.var "pair"))]]

theorem reverseCapture_correct :
    match compile reverseCapture with
    | .ok p => ∀ (b : Buffer) (args : Vector Word 0) (space : Nat),
        (p.run b args space).after.data = b.data.reverse
    | .error _ => False := by
  change ∀ (b : Buffer) (args : Vector Word 0) (_ : Nat),
    (mirrorSwap.scan ⟨b.data.toVector, args⟩).1.data.toArray = b.data.reverse
  intros
  rw [mirror_scan]
  rfl

end V.Borrow.Indexed
