import V.Loan.Compare

/-! Stream work and emission bounds use the same checked prices as loans. -/
namespace V.Stream

/-- One symbolic expression serves both numerical evaluation and printing. -/
inductive Formula where
  | affine (slope base : Nat)
  | add (a b : Formula)
  | worst (a b : Formula)
  | visits (factor : Nat) (each : Formula)

def Formula.lit (k : Nat) : Formula := .affine 0 k

def Formula.eval (n : Nat) : Formula → Nat
  | .affine k c => k * n + c
  | .add a b => eval n a + eval n b
  | .worst a b => max (eval n a) (eval n b)
  | .visits k a => k * n * eval n a

theorem Formula.mono (f : Formula) {n m : Nat} (h : n ≤ m) : f.eval n ≤ f.eval m := by
  induction f with
  | affine k c => exact Nat.add_le_add_right (Nat.mul_le_mul_left k h) c
  | add _ _ ih ik => exact Nat.add_le_add ih ik
  | worst _ _ ih ik => simp only [eval]; omega
  | visits k _ ih => exact Nat.mul_le_mul (Nat.mul_le_mul_left k h) ih

namespace Formula

/-- Keep common linear bounds readable without changing the expression evaluated
by the checker. Nested scans and data-dependent branches may need products and max. -/
def simplify : Formula → Formula
  | .affine m c => .affine m c
  | .add a b =>
    match simplify a, simplify b with
    | .affine m c, .affine k d => .affine (m+k) (c+d)
    | .affine 0 0, z | z, .affine 0 0 => z
    | x, y => .add x y
  | .worst a b =>
    match simplify a, simplify b with
    | .affine 0 x, .affine 0 y => .affine 0 (max x y)
    | .affine 0 0, z | z, .affine 0 0 => z
    | x, y => .worst x y
  | .visits k a =>
    match simplify a with
    | .affine 0 y => .affine (k*y) 0
    | z => .visits k z

theorem simplify_eval (f : Formula) (n : Nat) : f.simplify.eval n = f.eval n := by
  induction f with
  | affine _ _ => rfl
  | add a b ha hb =>
    simp only [simplify, eval, ← ha, ← hb]
    clear ha hb; split <;> simp_all [eval, Nat.add_mul] <;> omega
  | worst a b ha hb =>
    simp only [simplify, eval, ← ha, ← hb]
    clear ha hb; split <;> simp_all [eval]
  | visits k a ha =>
    simp only [simplify, eval, ← ha]
    clear ha; split <;> simp_all [eval, Nat.mul_right_comm]

/-- Keep a single size variable and the joins from the original expression. -/
private def multiple : Nat → Loan.Bound
  | 0 => .lit 0
  | 1 => .size
  | k => .mul (.lit k) .size

private theorem multiple_eval (k n : Nat) : (multiple k).eval n = k * n := by
  unfold multiple
  split <;> simp [Loan.Bound.eval]

private def translate : Formula → Loan.Bound
  | .affine k c => (multiple k).plus (.lit c)
  | .add a b => (translate a).plus (translate b)
  | .worst a b => .join (translate a) (translate b)
  | .visits k a => .mul (multiple k) (translate a)

private theorem translate_eval (x : Formula) (n : Nat) : x.translate.eval n = x.eval n := by
  induction x <;> simp_all [translate, Loan.Bound.eval, multiple_eval, eval]

def bound (x : Formula) := x.simplify.translate

theorem bound_eval (x : Formula) (n : Nat) : x.bound.eval n = x.eval n :=
  (translate_eval _ _).trans (simplify_eval x n)

end Formula
end V.Stream
