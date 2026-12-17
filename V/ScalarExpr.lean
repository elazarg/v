import V.Core

/-! Unsigned, wrapping words. A resolved helper carries a proof of its price.
Expressions can refer only to helpers already in scope. -/
namespace V.Scalar

abbrev Word := BitVec 32
abbrev Env := String → Word

def put (env : Env) (name : String) (value : Word) : Env :=
  fun key => if key = name then value else env key

inductive Bin where
  | add | sub | mul | div | mod | min | max
  | eq | ne | lt | le | gt | ge
  | band | bor | bxor | shl | shr
  deriving Repr, DecidableEq

inductive Un where
  | neg | bnot | not
  deriving Repr, DecidableEq

def flag (p : Bool) : Word := if p then 1 else 0

def Un.eval (op : Un) (x : Word) : Word :=
  match op with
  | .neg => -x
  | .bnot => ~~~x
  | .not => flag (x == 0)

/-- A large left shift must never construct a huge natural number. -/
def Bin.eval (op : Bin) (x y : Word) : Word :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y
  | .mod => x % y
  | .min => if x ≤ y then x else y
  | .max => if x ≤ y then y else x
  | .eq => flag (x == y)
  | .ne => flag (x != y)
  | .lt => flag (x < y)
  | .le => flag (x ≤ y)
  | .gt => flag (x > y)
  | .ge => flag (x ≥ y)
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y
  | .shl => if y.toNat < 32 then x <<< y.toNat else 0
  | .shr => if y.toNat < 32 then x >>> y.toNat else 0

/-- Specification terms have no access to mutable state or executable helpers.
A published term is indexed by argument position, independent of parameter spelling. -/
inductive Term (α : Type) where
  | lit (x : Word)
  | var (name : α)
  | unary (op : Un) (x : Term α)
  | bin (op : Bin) (x y : Term α)
  | select (c x y : Term α)
  deriving Repr, DecidableEq

namespace Term

def eval (env : α → Word) : Term α → Word
  | .lit x => x
  | .var name => env name
  | .unary op x => op.eval (x.eval env)
  | .bin op x y => op.eval (x.eval env) (y.eval env)
  | .select c x y => if c.eval env != 0 then x.eval env else y.eval env

def subst (σ : α → Term β) : Term α → Term β
  | .lit x => .lit x
  | .var name => σ name
  | .unary op x => .unary op (x.subst σ)
  | .bin op x y => .bin op (x.subst σ) (y.subst σ)
  | .select c x y => .select (c.subst σ) (x.subst σ) (y.subst σ)

theorem subst_eval (t : Term α) (σ : α → Term β) (env : β → Word) :
    (t.subst σ).eval env = t.eval (fun k => (σ k).eval env) := by
  induction t <;> simp_all [subst, eval]

private def symbol : Bin → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="
  | .band => "&" | .bor => "|" | .bxor => "^" | .shl => "<<" | .shr => ">>"
  | .min => "min" | .max => "max"

def render (name : α → String) : Term α → String
  | .lit x => toString x.toNat
  | .var k => name k
  | .unary op x =>
    (match op with | .not => "!" | .neg => "-" | .bnot => "~") ++ x.render name
  | .bin op x y =>
    if op == .min || op == .max then s!"{symbol op}({x.render name}, {y.render name})"
    else s!"({x.render name} {symbol op} {y.render name})"
  | .select c x y => s!"select({c.render name}, {x.render name}, {y.render name})"

end Term

def argument (names : List String) (key : String) : Term Nat :=
  match names.idxOf? key with
  | some i => .var i
  | none => .lit 0

def values (xs : List Word) (i : Nat) := xs[i]?.getD (0 : Word)

def bind (names : List String) (xs : List Word) : Env :=
  fun key => (argument names key).eval (values xs)

/-- The reference result when admitted by a concrete step budget. -/
def limit (fuel : Nat) (r : α × Nat) : Option (α × Nat) :=
  if r.2 ≤ fuel then some r else none

structure Helper where
  name : String
  params : List String
  inferred : Nat
  cost : Nat := inferred
  covered : inferred ≤ cost := by exact Nat.le_refl _
  run : List Word → Word × Nat
  metered : ∀ xs, (run xs).2 ≤ inferred
  within : List Word → Nat → Option (Word × Nat) := fun xs n => limit n (run xs)
  within_spec : ∀ xs n, within xs n = limit n (run xs) := by intros; rfl
  upper : Nat
  bounded : ∀ xs, (run xs).1.toNat ≤ upper
  result : Option (Term Nat) := none
  correct : ∀ xs t, result = some t → (run xs).1 = t.eval (values xs) := by
    intros; contradiction

theorem Helper.paid (h : Helper) (xs : List Word) : (h.run xs).2 ≤ h.cost :=
  Nat.le_trans (h.metered xs) h.covered

def Helper.eval (h : Helper) (xs : List Word) : Word := (h.run xs).1

def Helper.exactText (h : Helper) : String :=
  match h.result with
  | none => ""
  | some t => " result==" ++ t.render (fun i => h.params[i]?.getD s!"arg{i}")

instance : Repr Helper where reprPrec h _ := h.name

mutual
inductive Expr where
  | lit (x : Word)
  | var (name : String)
  | unary (op : Un) (x : Expr)
  | bin (op : Bin) (x y : Expr)
  | select (test yes no : Expr)
  | call (h : Helper) (args : Args)
  deriving Repr

inductive Args where
  | nil
  | cons (x : Expr) (more : Args)
  deriving Repr
end

def Args.ofList (xs : List Expr) : Args := xs.foldr Args.cons .nil

mutual
def Expr.cost : Expr → Nat
  | .lit _ | .var _ => 1
  | .unary _ x => x.cost + 1
  | .bin _ x y => x.cost + y.cost + 1
  | .select c x y => c.cost + x.cost + y.cost + 1
  | .call h args => args.cost + h.cost

def Args.cost : Args → Nat
  | .nil => 0
  | .cons e rest => e.cost + rest.cost
end

mutual
def Expr.run (e : Expr) (env : Env) : Word × Nat :=
  match e with
  | .lit x => (x, 1)
  | .var name => (env name, 1)
  | .unary op x =>
    let a := x.run env
    (op.eval a.1, a.2 + 1)
  | .bin op x y =>
    let a := x.run env
    let b := y.run env
    (op.eval a.1 b.1, a.2 + b.2 + 1)
  | .select c x y =>
    let test := c.run env
    let a := x.run env
    let b := y.run env
    (if test.1 != 0 then a.1 else b.1, test.2 + a.2 + b.2 + 1)
  | .call h args =>
    let a := args.run env
    let b := h.run a.1
    (b.1, a.2 + b.2)

def Args.run (args : Args) (env : Env) : List Word × Nat :=
  match args with
  | .nil => ([], 0)
  | .cons x rest =>
    let a := x.run env
    let b := rest.run env
    (a.1 :: b.1, a.2 + b.2)
end

namespace Budgeted

/-- Only invoke the continuation after deducting the first actual debit. -/
def next (fuel : Nat) (first : Option (α × Nat)) (k : α → Nat → Option (β × Nat)) :
    Option (β × Nat) := do
  let (x,c) ← first
  let (y,d) ← k x (fuel - c)
  return (y, c+d)

theorem next_spec (fuel : Nat) (first : α × Nat) (k : α → β × Nat) :
    next fuel (limit fuel first) (fun a n => limit n (k a)) =
      limit fuel ((k first.1).1, first.2 + (k first.1).2) := by
  simp only [next, limit]
  split
  · simp; split <;> simp_all <;> omega
  · simp; omega

end Budgeted

mutual
def Expr.runWithin (e : Expr) (env : Env) (fuel : Nat) : Option (Word × Nat) :=
  match e with
  | .lit x => limit fuel (x,1)
  | .var k => limit fuel (env k,1)
  | .unary op x => Budgeted.next fuel (x.runWithin env fuel) fun a f =>
    limit f (op.eval a,1)
  | .bin op x y => Budgeted.next fuel (x.runWithin env fuel) fun a f =>
    Budgeted.next f (y.runWithin env f) fun b g => limit g (op.eval a b,1)
  | .select c x y => Budgeted.next fuel (c.runWithin env fuel) fun v f =>
    Budgeted.next f (x.runWithin env f) fun a g =>
    Budgeted.next g (y.runWithin env g) fun b k => limit k (if v != 0 then a else b,1)
  | .call h args => Budgeted.next fuel (args.runWithin env fuel) h.within

def Args.runWithin (args : Args) (env : Env) (fuel : Nat) : Option (List Word × Nat) :=
  match args with
  | .nil => some ([],0)
  | .cons x rest => Budgeted.next fuel (x.runWithin env fuel) fun a f =>
    Budgeted.next f (rest.runWithin env f) fun xs g => limit g (a :: xs,0)
end

mutual
theorem Expr.runWithin_spec (e : Expr) (env : Env) (fuel : Nat) :
    e.runWithin env fuel = limit fuel (e.run env) := by
  cases e with
  | lit | var => rfl
  | unary _ x => simp only [Expr.runWithin, Expr.run, x.runWithin_spec, Budgeted.next_spec]
  | bin _ x y =>
    simp only [Expr.runWithin, Expr.run, x.runWithin_spec, y.runWithin_spec, Budgeted.next_spec, Nat.add_assoc]
  | select c x y =>
    simp only [Expr.runWithin, Expr.run, c.runWithin_spec, x.runWithin_spec, y.runWithin_spec,
      Budgeted.next_spec, Nat.add_assoc]
  | call h args =>
    have eq : h.within = fun xs n => limit n (h.run xs) := funext fun xs => funext (h.within_spec xs)
    simp only [Expr.runWithin, Expr.run, eq, args.runWithin_spec, Budgeted.next_spec]

theorem Args.runWithin_spec (args : Args) (env : Env) (fuel : Nat) :
    args.runWithin env fuel = limit fuel (args.run env) := by
  cases args with
  | nil => simp [Args.runWithin, Args.run, limit]
  | cons x rest =>
    simp only [Args.runWithin, Args.run, x.runWithin_spec, rest.runWithin_spec, Budgeted.next_spec,
      Nat.add_zero]
end

theorem Expr.runWithin_sound {e : Expr} {env : Env} {fuel : Nat} {r : Word × Nat}
    (h : e.runWithin env fuel = some r) : e.run env = r := by
  rw [runWithin_spec, limit] at h
  split at h <;> simp_all

theorem Expr.runWithin_none {e : Expr} {env : Env} {fuel : Nat} :
    e.runWithin env fuel = none ↔ fuel < (e.run env).2 := by
  simp [runWithin_spec, limit]

def Expr.eval (e : Expr) (env : Env) : Word := (e.run env).1

mutual
theorem Expr.paid (e : Expr) (env : Env) : (e.run env).2 ≤ e.cost := by
  cases e with
  | lit | var => exact Nat.le_refl _
  | unary _ x => exact Nat.add_le_add_right (x.paid env) _
  | bin _ x y => exact Nat.add_le_add_right (Nat.add_le_add (x.paid env) (y.paid env)) _
  | select c x y =>
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (c.paid env) (x.paid env)) (y.paid env)) _
  | call h args => exact Nat.add_le_add (args.paid env) (h.paid _)

theorem Args.paid (args : Args) (env : Env) : (args.run env).2 ≤ args.cost := by
  cases args with
  | nil => exact Nat.le_refl _
  | cons x rest => exact Nat.add_le_add (x.paid env) (rest.paid env)
end

end V.Scalar
