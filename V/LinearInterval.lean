import V.LinearBound

namespace V.Linear

/- Price variables belong to a typed local vector. A bound attached to
   a moving owner can outlive that vector. Interpret its indices in the
   caller's context, substituting both endpoints at every call. -/
inductive Endpoint where
  | lit (n : Nat)
  | param (i : Nat)
  deriving DecidableEq, Inhabited

abbrev Valuation := Nat → Word

def valuation (xs : Vector Word k) : Valuation := fun i =>
  if h : i < k then xs[i] else ⟨0, by decide⟩

namespace Endpoint

def eval (v : Valuation) : Endpoint → Nat
  | .lit n => n
  | .param i => (v i).val

/-- Valid independently of which actual words the caller supplies. -/
def le : Endpoint → Endpoint → Bool
  | .lit a, .lit b => decide (a ≤ b)
  | .param i, .param j => i == j
  | .lit a, .param _ => a == 0
  | .param _, .lit b => decide (radix - 1 ≤ b)

theorem le_sound {a b : Endpoint} (h : le a b) (v : Valuation) :
    a.eval v ≤ b.eval v := by
  cases a <;> cases b <;> simp_all [le, eval]
  exact Nat.le_trans (Nat.le_sub_one_of_lt (Fin.isLt _)) (by omega)

/-- Forget incomparable minima conservatively. -/
def meet (a b : Endpoint) : Endpoint :=
  if a.le b then a else if b.le a then b else .lit 0

theorem meet_le (a b : Endpoint) (v : Valuation) : (a.meet b).eval v ≤ a.eval v := by
  unfold meet
  split
  · exact Nat.le_refl _
  split
  · exact le_sound ‹_› v
  exact Nat.zero_le _

end Endpoint

structure Interval where
  lower : Endpoint
  upper : Endpoint

def Interval.exactly (n : Endpoint) : Interval := ⟨n,n⟩

def Interval.Contains (r : Interval) (v : Valuation) (n : Nat) : Prop :=
  r.lower.eval v ≤ n ∧ n ≤ r.upper.eval v

abbrev Context := Nat → Interval

def Context.identity : Context := fun i => .exactly (.param i)
def Context.unknown : Context := fun _ => ⟨.lit 0, .lit (radix - 1)⟩

def Context.Valid (ctx : Context) (v : Valuation) (xs : Vector Word k) : Prop :=
  ∀ i : Fin k, (ctx i.val).Contains v xs[i.val].val

theorem Context.identity_valid (xs : Vector Word k) :
    Context.Valid identity (valuation xs) xs := by
  intro i
  simp [identity, Interval.exactly, Interval.Contains, Endpoint.eval, valuation]

theorem Context.unknown_valid (v : Valuation) (xs : Vector Word k) :
    Context.Valid unknown v xs :=
  fun _ => ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (Fin.isLt _)⟩

def Operand.range (ctx : Context) : Operand k → Interval
  | .lit w => .exactly (.lit w.val)
  | .param i => ctx i.val

theorem Operand.range_valid {ctx : Context} {v : Valuation} {xs : Vector Word k}
    (op : Operand k) (h : Context.Valid ctx v xs) :
    (op.range ctx).Contains v (op.read xs).val := by
  cases op with
  | lit => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | param i => exact h i

def Operand.endpoint (op : Operand k) := (op.range Context.identity).lower

@[simp] theorem Operand.eval_endpoint (op : Operand k) (xs : Vector Word k) :
    op.endpoint.eval (valuation xs) = (op.read xs).val := by
  cases op <;> simp [endpoint, range, Context.identity, Interval.exactly, Endpoint.eval,
    valuation, read]

def Context.pass (ctx : Context) (args : Vector (Operand k) j) : Context :=
  fun i => if h : i < j then args[i].range ctx else unknown i

theorem Context.Valid.pass {ctx : Context} {v : Valuation} {xs : Vector Word k}
    (h : Context.Valid ctx v xs) (args : Vector (Operand k) j) :
    Context.Valid (ctx.pass args) v (args.map (Operand.read xs)) := by
  intro i
  simpa [Context.pass] using args[i.val].range_valid h

end V.Linear
