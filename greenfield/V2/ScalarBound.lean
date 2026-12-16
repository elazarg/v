import V2.ScalarExpr

/-! Conservative inclusive bounds for unsigned words. -/
namespace V2.Scalar

def largest := 2^32 - 1

theorem word_le (x : Word) : x.toNat ≤ largest := Nat.le_sub_one_of_lt x.isLt

private theorem flag_le (c : Bool) : (flag c).toNat ≤ 1 := by cases c <;> decide

def Bin.upper (op : Bin) (x y : Nat) : Nat :=
  match op with
  | .eq | .ne | .lt | .le | .gt | .ge => 1
  | .min | .band => Min.min x y
  | .max => Max.max x y
  | .div | .mod | .shr => x
  | .add => Min.min largest (x+y)
  | .mul => Min.min largest (x*y)
  | _ => largest

theorem Bin.bound (op : Bin) (x y : Word) {a b : Nat} (hx : x.toNat ≤ a) (hy : y.toNat ≤ b) :
    (op.eval x y).toNat ≤ op.upper a b := by
  cases op with
  | eq | ne | lt | le | gt | ge => exact flag_le _
  | min | max =>
    simp only [Bin.eval, upper, BitVec.le_def]
    split <;> omega
  | band =>
    rw [Bin.eval, BitVec.toNat_and]
    exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left hx, Nat.le_trans Nat.and_le_right hy⟩
  | shr =>
    rw [Bin.eval]
    split
    · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.le_trans (Nat.div_le_self ..) hx
    · exact Nat.zero_le _
  | div => exact Nat.le_trans (Nat.div_le_self ..) hx
  | mod => exact Nat.le_trans (Nat.mod_le ..) hx
  | add =>
    refine Nat.le_min.mpr ⟨word_le _, ?_⟩
    rw [Bin.eval, BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add hx hy)
  | mul =>
    refine Nat.le_min.mpr ⟨word_le _, ?_⟩
    rw [Bin.eval, BitVec.toNat_mul]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hx hy)
  | _ => exact word_le _

/-- A literal divisor is known exactly. Its upper bound alone would be
insufficient because a zero divisor leaves the dividend as the remainder. -/
def Expr.refineRight (right : Expr) (op : Bin) (left fallback : Nat) : Nat :=
  match op, right with
  | .mod, .lit d => if d.toNat = 0 then left else min left (d.toNat - 1)
  | .div, .lit d => left / d.toNat
  | .shr, .lit d => if d.toNat < 32 then left >>> d.toNat else 0
  | _, _ => fallback

theorem Expr.refineRight_bound (right : Expr) (op : Bin) (value : Word) (env : Env)
    (left fallback : Nat) (h : value.toNat ≤ left)
    (ok : (op.eval value (right.eval env)).toNat ≤ fallback) :
    (op.eval value (right.eval env)).toNat ≤ right.refineRight op left fallback := by
  unfold refineRight
  split
  · rename_i d
    change value.toNat % d.toNat ≤ _
    split
    · exact Nat.le_trans (Nat.mod_le ..) h
    · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le ..) h,
        Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))⟩
  · exact Nat.div_le_div_right h
  · rename_i d
    change (Bin.shr.eval value d).toNat ≤ _
    rw [Bin.eval]
    split
    · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right h
    · exact Nat.zero_le _
  · exact ok

def Expr.upper : Expr → Nat
  | .lit x => x.toNat
  | .var _ => largest
  | .unary .not _ => 1
  | .unary _ _ => largest
  | .bin op x y =>
    let left := x.upper
    y.refineRight op left (op.upper left y.upper)
  | .select _ x y => Max.max x.upper y.upper
  | .call h _ => h.upper

theorem Expr.bounded (e : Expr) (env : Env) : (e.eval env).toNat ≤ e.upper := by
  cases e with
  | lit => exact Nat.le_refl _
  | var => exact word_le _
  | unary op _ =>
    cases op with
    | not => exact flag_le _
    | _ => exact word_le _
  | bin op x y =>
    exact y.refineRight_bound op _ env _ _ (x.bounded env)
      (op.bound _ _ (x.bounded env) (y.bounded env))
  | select c x y =>
    simp only [eval, run, upper]
    split
    · exact Nat.le_trans (x.bounded env) (Nat.le_max_left ..)
    · exact Nat.le_trans (y.bounded env) (Nat.le_max_right ..)
  | call h args => exact h.bounded _

end V2.Scalar
