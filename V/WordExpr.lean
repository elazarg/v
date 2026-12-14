import V.PoolSyntax
import V.Buffer

namespace V

/-- Word operators have the same semantics in every frame. -/
def Bin.evalWord (op : Bin) (x y : Word) : Word :=
  let v := match op with
    | .add => x.val + y.val
    | .sub => x.val + radix - y.val
    | .mul => x.val * y.val
    | .div => x.val / y.val
    | .mod => x.val % y.val
  ⟨v % radix, Nat.mod_lt _ (by decide)⟩

def Cmp.evalWord (op : Cmp) (x y : Word) : Word :=
  if op.test x.val y.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem Cmp.evalWord_le (op : Cmp) (x y : Word) : (op.evalWord x y).val ≤ 1 := by
  unfold evalWord
  split <;> decide

def Word.select (test yes no : Word) : Word := if test.val != 0 then yes else no

/-- The count elaborator takes minima and literal quotients in Nat.
    Both agree with the word operations whenever the operands fit. -/
theorem Bin.div_val (x y : Word) : (Bin.div.evalWord x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)

theorem Word.min_val (x y : Word) : (min x y).val = Nat.min x.val y.val := rfl

end V
