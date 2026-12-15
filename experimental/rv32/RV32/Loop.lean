import V.Scan
import V.WordExpr

namespace RV32.Loop
open V

/-- Interpret the same two subtraction operations in the LLVM printer and
    in the word model. A reverse offset is relative to the full length. -/
def address [Monad m] (sub : α → α → m α) (one length offset : α) (reverse : Bool) : m α := do
  if reverse then sub (← sub length offset) one else return offset

private def one : Word := ⟨1, by decide⟩

def index (length offset : Word) (reverse : Bool) : Word :=
  Id.run (address (fun x y => pure (Bin.sub.evalWord x y)) one length offset reverse)

private theorem sub_exact (x y : Word) (h : y.val ≤ x.val) :
    (Bin.sub.evalWord x y).val = x.val - y.val := by
  change (x.val + radix - y.val) % radix = _
  rw [show x.val + radix - y.val = x.val - y.val + radix by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

/-- At each live unsigned comparison the target address equals the source
    cursor. Both the address and the latch increment fit a word, even for
    a maximal-length region. This statement excludes byte scaling in GEP. -/
theorem live (length count offset : Word) (reverse : Bool)
    (cap : count.val ≤ length.val) (visit : offset.val < count.val) :
    (index length offset reverse).val =
      (Scan.cursor reverse length.val offset.val (by omega)).val ∧
    (Bin.add.evalWord offset one).val = offset.val + 1 := by
  constructor
  · cases reverse with
    | false => rfl
    | true =>
      change (Bin.sub.evalWord (Bin.sub.evalWord length offset) one).val =
        length.val - (offset.val + 1)
      have h := sub_exact length offset (by omega)
      have enough : one.val ≤ (Bin.sub.evalWord length offset).val := by
        change 1 ≤ _
        omega
      rw [sub_exact _ _ enough, h]
      change length.val - offset.val - 1 = _
      omega
  · change (offset.val + 1) % radix = _
    exact Nat.mod_eq_of_lt (by have := count.isLt; omega)

/-- With the driver width limit, scaling a live index by four also fits
    the positive signed displacement range of a 32-bit word pointer. -/
theorem word_bytes (length count offset : Word) (reverse : Bool)
    (width : length.val ≤ 65535) (cap : count.val ≤ length.val)
    (visit : offset.val < count.val) :
    let displacement := 4 * (index length offset reverse).val
    displacement + 3 < 4 * length.val ∧ displacement + 3 < 2147483648 := by
  have inside := (Scan.cursor reverse length.val offset.val (by omega)).isLt
  have same := (live length count offset reverse cap visit).1
  dsimp only
  omega

end RV32.Loop
