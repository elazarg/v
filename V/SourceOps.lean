import V.WordExpr

namespace V.WordSource

/-- Unsigned 32-bit vectors give a separate executable specification of
    wrapping arithmetic. Lean's unsigned division by zero returns zero
    and its unsigned remainder by zero returns the dividend. -/
def bits (x : Word) : BitVec 32 := .ofFin x

theorem bits_nat (x : Word) : (bits x).toNat = x.val := rfl

def arithmetic (op : Bin) (x y : Word) : Word :=
  let a := bits x
  let b := bits y
  (match op with
   | .add => a + b
   | .sub => a - b
   | .mul => a * b
   | .div => a / b
   | .mod => a % b).toFin

def flag (op : Cmp) (x y : Word) : Word :=
  let a := bits x
  let b := bits y
  let yes := match op with
    | .eq => decide (a = b)
    | .ne => decide (a ≠ b)
    | .lt => decide (a < b)
    | .le => !decide (b < a)
    | .gt => decide (b < a)
    | .ge => !decide (a < b)
  (if yes then (1 : BitVec 32) else 0).toFin

def smaller (x y : Word) := if bits y < bits x then y else x

def mux (t x y : Word) := if bits t = 0 then y else x

theorem arithmetic_eq (op : Bin) (x y : Word) :
    arithmetic op x y = op.evalWord x y := by
  apply Fin.ext
  have toNat (v : BitVec 32) : v.toFin.val = v.toNat := rfl
  cases op <;> simp only [arithmetic, toNat, bits_nat, BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod, Bin.evalWord]
  · rfl
  · have h := y.isLt
    change (radix - y.val + x.val) % radix = (x.val + radix - y.val) % radix
    congr 1
    omega
  · rfl
  · exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt)).symm
  · exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) x.isLt)).symm

theorem flag_eq (op : Cmp) (x y : Word) : flag op x y = op.evalWord x y := by
  cases op <;> simp [flag, bits_nat, Cmp.evalWord, Cmp.test, BitVec.lt_def, BitVec.toNat_eq]
  all_goals split <;> rfl

theorem smaller_eq (x y : Word) : smaller x y = min x y := by
  unfold smaller
  simp only [BitVec.lt_def, bits_nat]
  apply Fin.ext
  rw [Word.min_val]
  split
  · exact (Nat.min_eq_right (by omega)).symm
  · exact (Nat.min_eq_left (by omega)).symm

theorem mux_eq (t x y : Word) : mux t x y = Word.select t x y := by
  simp [mux, Word.select, bits_nat, BitVec.toNat_eq]

end V.WordSource
