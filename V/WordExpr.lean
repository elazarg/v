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

/-- A scalar context supplies the meaning of a count and the evidence
    needed to use it as a word. In an array frame both are already words.
    Ownership carries symbolic bounds. A pool has concrete values. -/
structure ScalarContext (C W : Type u) where
  literal : Nat → Except String C
  variableRef : String → Except String C
  length : String → Except String C
  minimum : C → C → C
  quotient : C → Nat → Except String C
  asWord : C → Except String W
  binary : Bin → W → W → C
  compare : Cmp → W → W → C
  select : W → W → W → C
  invoke : (code : WordCode) → Vector W code.params.length → C

mutual
/-- Only minima and positive literal quotients can consume counts
    directly. Check word operands eagerly, even in an unselected arm. -/
def Expr.scalar (ctx : ScalarContext C W) : Expr → Except String C
  | .lit n => ctx.literal n
  | .var name => ctx.variableRef name
  | .length path => ctx.length path
  | .min a b => return ctx.minimum (← a.scalar ctx) (← b.scalar ctx)
  | .bin .div a (.lit (d + 1)) => do ctx.quotient (← a.scalar ctx) (d + 1)
  | .bin op a b => do
    let left ← a.scalar ctx
    let x ← (ctx.asWord left).mapError fun msg =>
      match op, b with
      | .div, .lit 0 => s!"{msg}. Count division requires a positive natural number divisor"
      | _, _ => msg
    let y ← ctx.asWord (← b.scalar ctx)
    return ctx.binary op x y
  | .compare op a b => do
    let x ← ctx.asWord (← a.scalar ctx)
    let y ← ctx.asWord (← b.scalar ctx)
    return ctx.compare op x y
  | .select c a b => do
    let test ← ctx.asWord (← c.scalar ctx)
    let yes ← ctx.asWord (← a.scalar ctx)
    let no ← ctx.asWord (← b.scalar ctx)
    return ctx.select test yes no
  | .invoke name args code => do
    let some code := code | throw s!"unlinked word function '{name}'"
    let values ← Expr.scalarArgs ctx args
    if h : values.length = code.params.length then
      return ctx.invoke code ⟨values.toArray, by simpa using h⟩
    throw s!"wrong number of arguments for word function '{name}'"
termination_by structural e => e

def Expr.scalarArgs (ctx : ScalarContext C W) : List Expr → Except String (List W)
  | [] => return []
  | arg :: args => do
    let value ← ctx.asWord (← arg.scalar ctx)
    return value :: (← Expr.scalarArgs ctx args)
termination_by structural args => args
end

end V
