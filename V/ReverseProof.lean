import V.ArrayChecker

namespace V.Borrow.Indexed

variable {k n : Nat}

/-- Swap the two endpoints of the still untouched interval. -/
def mirrorSwap : Block k 2 :=
  .swap ⟨1, fun i => ⟨i.val, by omega⟩⟩
    ⟨5, fun {n} i => ⟨n - 1 - i.val, by omega⟩⟩

/-- The remaining iterations reverse the middle interval, leaving
    both previously processed ends alone. -/
private theorem mirror_go (s : State k n) (work left : Nat) (h : left ≤ n / 2)
    (j : Nat) (hj : j < n) :
    (mirrorSwap.go s work left h).1.data[j] =
      if n / 2 - left ≤ j ∧ n / 2 - left ≤ n - 1 - j then
        s.data[n - 1 - j]'(by omega)
      else s.data[j] := by
  induction left generalizing s work with
  | zero =>
    rw [Block.go]
    split
    · have he : j = n - 1 - j := by omega
      congr 1
    · rfl
  | succ left ih =>
    rw [Block.go, ih]
    simp only [mirrorSwap, Action.swap, Timed.full, Vector.getElem_swap]
    repeat' first | rfl | split | (congr 1; omega) | omega

theorem mirror_scan (s : State k n) : (mirrorSwap.scan s).1.data = s.data.reverse := by
  ext j hj
  rw [Block.scan, mirror_go, Vector.getElem_reverse]
  simp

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
