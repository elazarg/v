import V.BoundSearch

namespace V.Cost

/-- Moving to a larger prefix can cross a bit boundary. For an append
    this yields bits(n+1) ≤ 2*bits(n), including n = 0 and n = 1. -/
private theorem bits_add_le (n k : Nat) (hk : k ≠ 0) :
    (n+k).log2 + 1 ≤ (k.log2 + 2) * (n.log2 + 1) := by
  let m := max (n.log2 + 1) (k.log2 + 1)
  have hn : n < 2^m := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  have h : k < 2^m := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  have log : (n + k).log2 < m+1 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_succ]
    omega
  unfold m at log
  rw [Nat.mul_succ, Nat.add_mul]
  omega

private def unshiftBits : Cost → Cost
  | .bits (k+1) => .mul (.lit ((k+1).log2 + 2)) (.bits 0)
  | .add a b => .add a.unshiftBits b.unshiftBits
  | .mul a b => .mul a.unshiftBits b.unshiftBits
  | c => c

private theorem unshift_sound (a : Cost) (n : Nat) :
    a.eval n ≤ a.unshiftBits.eval n := by
  induction a with
  | bits k =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact bits_add_le n (k+1) (Nat.succ_ne_zero _)
  | add _ _ ha hb => exact Nat.add_le_add ha hb
  | mul _ _ ha hb => exact Nat.mul_le_mul ha hb
  | _ => exact Nat.le_refl _

structure Common (a b : Cost) where
  bound : Cost
  left : ∀ n, a.eval n ≤ bound.eval n
  right : ∀ n, b.eval n ≤ bound.eval n

/-- Prefer an existing arm if it already covers the other. Widening
    is used only as evidence, never to increase the resulting price. -/
def common (a b : Cost) : Common a b :=
  if h : a.unshiftBits.le b then
    ⟨b, fun n => Nat.le_trans (unshift_sound a n) (le_sound h n), fun _ => Nat.le_refl _⟩
  else if h : b.unshiftBits.le a then
    ⟨a, fun _ => Nat.le_refl _, fun n => Nat.le_trans (unshift_sound b n) (le_sound h n)⟩
  else ⟨a.join b, le_join_left a b, le_join_right a b⟩

end V.Cost
