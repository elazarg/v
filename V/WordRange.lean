import V.WordTerm

namespace V.Bin

/-- Wrapping can only decrease the natural sum or product. A subtraction
    can underflow, while even remainder by zero never exceeds the dividend. -/
def bound (op : Bin) (x y : Nat) : Nat :=
  match op with
  | .add => min (radix - 1) (x + y)
  | .mul => min (radix - 1) (x * y)
  | .sub => radix - 1
  | .div | .mod => x

theorem bounded (op : Bin) (x y : Word) (hx : x.val ≤ a) (hy : y.val ≤ b) :
    (op.evalWord x y).val ≤ bound op a b := by
  have fits := Nat.le_sub_one_of_lt (op.evalWord x y).isLt
  cases op with
  | add => exact Nat.le_min.mpr ⟨fits, Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add hx hy)⟩
  | mul => exact Nat.le_min.mpr ⟨fits, Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hx hy)⟩
  | sub => exact fits
  | div => exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans (Nat.div_le_self ..) hx)
  | mod => exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans (Nat.mod_le ..) hx)

/-- A positive literal divisor gives a tighter bound. The two zero
    cases are different in V, including at the largest dividend. -/
def withLiteral (op : Bin) (x : Nat) (y : Word) : Nat :=
  match op with
  | .mod => if y.val = 0 then x else min x (y.val - 1)
  | .div => x / y.val
  | _ => op.bound x y.val

theorem bounded_literal (op : Bin) (x y : Word) (hx : x.val ≤ a) :
    (op.evalWord x y).val ≤ op.withLiteral a y := by
  cases op with
  | div => exact Nat.le_trans (Nat.mod_le ..) (Nat.div_le_div_right hx)
  | mod =>
    have le := Bin.bounded .mod x y hx (Nat.le_refl y.val)
    simp only [withLiteral]
    split
    · exact le
    · rename_i h
      exact Nat.le_min.mpr ⟨le, Nat.le_trans (Nat.mod_le ..)
        (Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero h)))⟩
  | _ => exact Bin.bounded _ x y hx (Nat.le_refl _)

end V.Bin

namespace V.WordTerm

variable {k : Nat}

def upper : WordTerm k → Nat
  | .lit w => w.val
  | .arg _ => radix - 1
  | .cmp .. => 1
  | .minimum l r => min l.upper r.upper
  | .choose _ l r => max l.upper r.upper
  | .bin op l r => match r with
    | .lit y => op.withLiteral l.upper y
    | _ => op.bound l.upper r.upper

theorem eval_le (xs : Vector Word k) (t : WordTerm k) : (t.eval xs).val ≤ t.upper := by
  induction t with
  | lit => exact Nat.le_refl _
  | arg => exact Nat.le_sub_one_of_lt (Fin.isLt _)
  | cmp => exact Cmp.evalWord_le ..
  | minimum a b l r => exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) l, Nat.le_trans (Nat.min_le_right ..) r⟩
  | choose c a b _ l r =>
    simp only [eval, upper, Word.select]
    split
    · exact Nat.le_trans l (Nat.le_max_left ..)
    · exact Nat.le_trans r (Nat.le_max_right ..)
  | bin op a b l r =>
    cases b <;> first | exact op.bounded_literal _ _ l | exact op.bounded _ _ l r

end V.WordTerm
