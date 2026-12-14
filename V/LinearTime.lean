import V.TimeBase
import V.TimeTerms

namespace V.Linear.Time

def add (a b : Time k) : Time k :=
  ⟨a.linear.add b.linear, Terms.add a.terms b.terms⟩

@[simp] theorem eval_add (a b : Time k) (c : Nat) (xs : Vector Word k) :
    (a.add b).eval c xs = a.eval c xs + b.eval c xs := by
  simp only [eval, add, Form.eval_add, Terms.eval_add]
  omega

def join (a b : Time k) : Time k :=
  ⟨a.linear.join b.linear, Terms.join a.terms b.terms⟩

theorem eval_join (a b : Time k) (c : Nat) (xs : Vector Word k) :
    max (a.eval c xs) (b.eval c xs) ≤ (a.join b).eval c xs := by
  have := Form.eval_join a.linear b.linear c xs
  have := Terms.eval_join a.terms b.terms c xs
  simp only [eval, join]
  omega

def dominated (a b : Time k) : Bool :=
  a.linear.dominated b.linear && Terms.dominated a.terms b.terms

theorem eval_le_of_dominated {a b : Time k} (h : dominated a b = true)
    (c : Nat) (xs : Vector Word k) : a.eval c xs ≤ b.eval c xs := by
  obtain ⟨hl, hq⟩ := Bool.and_eq_true_iff.mp h
  exact Nat.add_le_add (Form.eval_le_of_dominated hl c xs) (Terms.eval_le_of_dominated hq c xs)

def scale (n : Nat) (p : Time k) : Time k :=
  if n == 0 then const 0
  else ⟨p.linear.scale n, p.terms.map fun t => (t.1, n * t.2)⟩

@[simp] theorem eval_scale (n : Nat) (p : Time k) (c : Nat) (xs : Vector Word k) :
    (p.scale n).eval c xs = n * p.eval c xs := by
  unfold scale
  split
  · simp_all
  · simp only [eval, Form.eval_scale, Nat.mul_add]
    congr 1
    generalize p.terms = ts
    induction ts with
    | nil => simp [Terms.eval]
    | cons t ts ih =>
      simp only [List.map_cons, Terms.eval, List.foldr_cons, Nat.mul_add, Nat.mul_assoc] at *
      rw [ih]

private def index : Atom k → Nat
  | .capacity => 0
  | .param i => i.val + 1

/-- Put products in a fixed order, including after renaming word parameters. -/
private def cross (x y : Atom k) : Time k :=
  ⟨.const 0, [(if index x ≤ index y then (x,y) else (y,x), 1)]⟩

private theorem eval_cross (x y : Atom k) (c : Nat) (xs : Vector Word k) :
    (cross x y).eval c xs = x.eval c xs * y.eval c xs := by
  unfold cross
  split <;> simp [eval, Terms.eval, Nat.mul_comm]

private def variableForm : Atom k → Form k
  | .capacity => .capacity
  | .param i => .operand (.param i)

private theorem eval_variable (x : Atom k) (c : Nat) (xs : Vector Word k) :
    (variableForm x).eval c xs = x.eval c xs := by
  cases x <;> simp [variableForm, Atom.eval, Operand.read]

/-- Multiply an affine expression by a common factor. The caller supplies
    the products with each basis variable. Skip zero weights before building
    the corresponding products. -/
private def expand (a : Form k) (one : Time k) (row : Atom k → Time k) : Time k :=
  let part := fun (x : Atom k) (n : Nat) =>
    if n == 0 then const 0 else (row x).scale n
  (List.finRange k).foldr (fun i acc => (part (.param i) a.weights[i.val]).add acc)
    ((one.scale a.base).add (part .capacity a.cap))

private theorem eval_expand (a : Form k) (one : Time k) (row : Atom k → Time k)
    (c : Nat) (xs : Vector Word k)
    (h : ∀ x, (row x).eval c xs = x.eval c xs * one.eval c xs) :
    (expand a one row).eval c xs = a.eval c xs * one.eval c xs := by
  have part (x : Atom k) (n : Nat) :
      (if n == 0 then const 0 else (row x).scale n).eval c xs =
        n * x.eval c xs * one.eval c xs := by
    split <;> simp_all [Nat.mul_assoc]
  unfold expand
  conv => rhs; lhs; unfold Form.eval
  generalize List.finRange k = is
  induction is with
  | nil =>
    simp only [List.foldr_nil, eval_add, eval_scale, part, Atom.eval, Form.dot]
    simp [Nat.add_mul]
  | cons i is ih =>
    simp only [List.foldr_cons, eval_add, part, ih]
    simp [Atom.eval, Form.dot, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The only multiplication needed by the flow analysis has two affine
    factors. A product never feeds another product as an operand. -/
def product (a b : Form k) : Time k :=
  expand a (ofForm b) fun x => expand b (ofForm (variableForm x)) (cross · x)

@[simp] theorem eval_product (a b : Form k) (c : Nat) (xs : Vector Word k) :
    (product a b).eval c xs = a.eval c xs * b.eval c xs := by
  unfold product
  rw [eval_expand]
  · rfl
  · intro x
    rw [eval_expand]
    · simp [eval_variable, Nat.mul_comm]
    · intro y
      simp [eval_cross, eval_variable]

private def subst (ts : Terms j) (f : Atom j → Form k) (base : Form k) : Time k :=
  ts.foldr (fun t acc => ((product (f t.1.1) (f t.1.2)).scale t.2).add acc) (ofForm base)

private theorem eval_subst (ts : Terms j) (f : Atom j → Form k) (base : Form k)
    (c d : Nat) (xs : Vector Word k) (ys : Vector Word j)
    (h : ∀ x, (f x).eval c xs = x.eval d ys) :
    (subst ts f base).eval c xs = base.eval c xs + Terms.eval ts d ys := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [subst, List.foldr_cons, eval_add, eval_scale, eval_product, h, Terms.eval,
      Nat.mul_assoc] at *
    rw [ih]
    omega

def after (p : Time k) (growth : Form k) : Time k :=
  subst p.terms (fun x => (variableForm x).after growth) (p.linear.after growth)

@[simp] theorem eval_after (p : Time k) (growth : Form k) (c : Nat) (xs : Vector Word k) :
    (p.after growth).eval c xs = p.eval (c + growth.eval c xs) xs := by
  rw [after, eval_subst _ _ _ c (c + growth.eval c xs) xs xs]
  · rw [Form.eval_after]; rfl
  · intro x; simp [eval_variable]

def pass (p : Time j) (args : Vector (Operand k) j) : Time k :=
  subst p.terms (fun x => (variableForm x).pass args) (p.linear.pass args)

@[simp] theorem eval_pass (p : Time j) (args : Vector (Operand k) j) (c : Nat) (xs : Vector Word k) :
    (p.pass args).eval c xs = p.eval c (args.map (Operand.read xs)) := by
  rw [pass, eval_subst _ _ _ c c xs (args.map (Operand.read xs))]
  · rw [Form.eval_pass]; rfl
  · intro x; simp [eval_variable]

end V.Linear.Time

namespace V.Linear

variable {k : Nat}

/- All price coefficients are nonnegative, including those of products.
   Consequently a pointwise increase of the word arguments can only raise
   a price. This need not preserve an edge's logical conditions. -/
def WordsLE (xs ys : Vector Word k) : Prop :=
  ∀ i : Fin k, xs[i.val].val ≤ ys[i.val].val

variable {xs ys : Vector Word k}

theorem Form.monoWords (f : Form k) (c : Nat) (h : WordsLE xs ys) :
    f.eval c xs ≤ f.eval c ys := by
  apply Nat.add_le_add_left
  induction List.finRange k with
  | nil => exact Nat.le_refl _
  | cons i _ ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (h i)) ih

theorem Time.monoWords (p : Time k) (c : Nat) (h : WordsLE xs ys) :
    p.eval c xs ≤ p.eval c ys := by
  have atom (a : Atom k) : a.eval c xs ≤ a.eval c ys := by
    cases a with
    | capacity => exact Nat.le_refl _
    | param i => exact h i
  apply Nat.add_le_add (p.linear.monoWords c h)
  induction p.terms with
  | nil => exact Nat.le_refl _
  | cons t _ ih =>
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (atom t.1.1)) (atom t.1.2)) ih

end V.Linear
