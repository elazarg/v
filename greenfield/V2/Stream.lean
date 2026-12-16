import V2.Stream.Sound
import V2.Stream.Parser

namespace V2.Stream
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

private def timesN (k : Nat) : String := if k == 1 then "n" else s!"{k}*n"

private def render : Formula → String
  | .affine 0 c => toString c
  | .affine k 0 => timesN k
  | .affine k c => s!"({timesN k} + {c})"
  | .add a b => s!"({render a} + {render b})"
  | .worst a b => s!"max({render a}, {render b})"
  | .visits k a => s!"{timesN k}*{render a}"

def print (f : Formula) : String := render f.simplify

end Formula

def Func.formula (f : Func) : String := (f.body.bound true).print

def Func.widthFormula (f : Func) : String := (f.body.bound false).print

end V2.Stream
