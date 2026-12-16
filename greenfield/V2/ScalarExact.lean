import V2.ScalarCode

/-!
Exact results are checked by symbolic substitution on the compiled helper.
A small set of word identities handles common equivalent spellings. Any
unresolved comparison fails closed, including exhausted symbolic budgets.
-/
namespace V2.Scalar

namespace Term

private theorem triple (a b : Word) : a + b + b + b = a + b * 3 := by
  have h : (3 : Word) = 1 + 1 + 1 := by decide
  rw [h, BitVec.mul_add, BitVec.mul_add]
  simp [BitVec.add_assoc]

private def combine (t : Term Nat) : Term Nat :=
  match t with
  | .bin .add (.bin .add (.bin .add a b) c) d =>
    if b = c ∧ b = d then .bin .add a (.bin .mul b (.lit 3)) else t
  | _ => t

private theorem combine_eq (t : Term Nat) (env : Nat → Word) :
    t.combine.eval env = t.eval env := by
  unfold combine
  split
  · split
    · rename_i h
      rw [← h.1, ← h.2]
      exact (triple _ _).symm
    · rfl
  · rfl

private def symmetric : Bin → Bool
  | .add | .mul | .min | .max | .eq | .ne | .band | .bor | .bxor => true
  | _ => false

private theorem swap_eq {op : Bin} (h : symmetric op = true) (a b : Word) :
    op.eval b a = op.eval a b := by
  cases op <;> simp only [symmetric, Bool.false_eq_true] at h <;> try contradiction
  case add => exact BitVec.add_comm ..
  case mul => exact BitVec.mul_comm ..
  case eq => exact congrArg flag BEq.comm
  case ne => exact congrArg flag bne_comm
  case band => exact BitVec.and_comm ..
  case bor => exact BitVec.or_comm ..
  case bxor => exact BitVec.xor_comm ..
  case min | max =>
    simp only [Bin.eval, BitVec.le_def]
    split <;> split <;> first | rfl | (apply BitVec.eq_of_toNat_eq; omega) | omega

/-- Literals go last, keeping zero tests in the form used by `choose`.
Tag parameter positions to distinguish slot zero from the word zero. -/
private def before (x y : Term Nat) : Bool :=
  match x,y with
  | .lit a, .lit b => a > b
  | .lit _, _ => false
  | _, .lit _ => true
  | _, _ =>
    let key := fun i => "arg" ++ toString i
    x.render key < y.render key

private def reduce (op : Bin) (a b : Term Nat) : Term Nat :=
  if b = .lit 0 then
    match op with
    | .add | .sub | .mod | .max | .bor | .bxor | .shl | .shr => a
    | .mul | .div | .min | .band => .lit 0
    | _ => .bin op a b
  else if b = .lit 1 then
    match op with
    | .mul | .div => a
    | .mod => .lit 0
    | _ => .bin op a b
  else if a = b then
    match op with
    | .min | .max | .bor | .band => a
    | .eq | .le | .ge => .lit 1
    | .ne | .lt | .gt | .sub | .bxor | .mod => .lit 0
    | _ => .bin op a b
  else .bin op a b

private theorem reduce_eq (op : Bin) (a b : Term Nat) (env : Nat → Word) :
    (reduce op a b).eval env = op.eval (a.eval env) (b.eval env) := by
  unfold reduce
  split
  · subst b
    cases op <;> simp [eval, Bin.eval, BitVec.le_def] <;> intro h <;> apply BitVec.eq_of_toNat_eq <;> simp [h]
  split
  · subst b
    cases op <;> simp [eval, Bin.eval]
  split
  · subst b
    cases op <;> simp [eval, Bin.eval, flag]
  · rfl

private def commutative (op : Bin) (a b : Term Nat) : Term Nat :=
  if symmetric op && before b a then reduce op b a else reduce op a b

private theorem commutative_eq (op : Bin) (a b : Term Nat) (env : Nat → Word) :
    (commutative op a b).eval env = op.eval (a.eval env) (b.eval env) := by
  unfold commutative
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact (reduce_eq ..).trans (swap_eq h.1 _ _)
  · exact reduce_eq ..

private def choose (c x y : Term Nat) : Term Nat :=
  if x = .lit 1 ∧ y = .lit 0 then .bin .ne c (.lit 0)
  else match c with
    | .bin .eq a (.lit k) => if k = 0 then .select a y x else .select c x y
    | _ => .select c x y

private theorem choose_eq (c x y : Term Nat) (env : Nat → Word) :
    (choose c x y).eval env = (if c.eval env != 0 then x.eval env else y.eval env) := by
  unfold choose
  split
  · rename_i h
    rw [h.1, h.2]
    rfl
  · split
    · rename_i a k
      split
      · subst k
        by_cases h : a.eval env = 0 <;> simp [eval, Bin.eval, flag, h]
      · rfl
    · rfl

private def norm : Term Nat → Term Nat
  | .lit x => .lit x
  | .var i => .var i
  | .unary op x => .unary op x.norm
  | .bin op a b => commutative op a.norm b.norm
  | .select c a b => choose c.norm a.norm b.norm

private theorem norm_eval (t : Term Nat) (env : Nat → Word) : t.norm.eval env = t.eval env := by
  induction t <;> simp_all [norm, eval, commutative_eq, choose_eq]

def agrees (a b : Term Nat) : Bool := decide (a.combine.norm = b.combine.norm)

theorem agrees_sound {a b : Term Nat} (ok : a.agrees b = true) (env : Nat → Word) :
    a.eval env = b.eval env := by
  have same : a.combine.norm = b.combine.norm := of_decide_eq_true ok
  simpa only [norm_eval, combine_eq] using congrArg (Term.eval env) same

end Term

def Helper.preserves (a b : Helper) : Bool :=
  match b.result with
  | none => true
  | some t => a.result.any (·.agrees t)

theorem Helper.preserves_sound {a b : Helper} (ok : a.preserves b = true)
    (xs : List Word) (t : Term Nat) (promise : b.result = some t) :
    (a.run xs).1 = t.eval (values xs) := by
  simp only [preserves, promise] at ok
  cases h : a.result with
  | none => simp [h] at ok
  | some u =>
    simp only [h, Option.any_some] at ok
    exact (a.correct xs u h).trans (Term.agrees_sound ok _)

/-- Formulas in a public interface refer to slots in the argument list. -/
def Expr.promise (e : Expr) (params : List String) : Option (Term Nat) := do
  let (t,_) ← e.symbol.run 65536
  guard (t.val.nodes ≤ 1024)
  return t.val.subst (argument params)

def WordCode.Answer.certify (a : Answer) (name : String) (params : List String)
    (claim : Term Nat) : Except String Helper := do
  let some (⟨t,ok⟩,_) := a.formula.run 65536
    | throw s!"'{name}' cannot establish exact result within the symbolic fragment and budget"
  if h : (t.subst (argument params)).agrees claim then
    return {a.helper name params with
      result := some claim
      correct := by
        intro xs goal he
        cases he
        have body := ok {params := bind params xs} rfl
        have eq := Term.agrees_sound h (values xs)
        rw [Term.subst_eval] at eq
        have env : ({params := bind params xs} : Frame).env = bind params xs := by
          funext k
          simp [Frame.env]
        rw [env] at body
        exact body.trans eq}
  throw s!"'{name}' exact result unproved"

end V2.Scalar
