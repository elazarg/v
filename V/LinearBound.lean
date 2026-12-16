import V.Buffer

namespace V.Linear

/-- The only word operands of an ownership operation are literals and
    immutable parameters. Retain their identities across nested calls. -/
inductive Operand (k : Nat) where
  | lit (x : Word)
  | param (i : Fin k)
  deriving DecidableEq

def Operand.read (args : Vector Word k) : Operand k → Word
  | .lit x => x
  | .param i => args[i.val]

/-- Nonnegative affine bounds in the incoming capacity and word arguments.
    Materializing coefficients keeps repeated helper calls compact. -/
structure Form (k : Nat) where
  base : Nat
  cap : Nat
  weights : Vector Nat k

namespace Form

def const (n : Nat) : Form k := ⟨n, 0, Vector.replicate k 0⟩
def capacity : Form k := ⟨0, 1, Vector.replicate k 0⟩
def operand : Operand k → Form k
  | .lit x => const x.val
  | .param i => ⟨0, 0, Vector.ofFn (fun j => if j = i then 1 else 0)⟩

def add (a b : Form k) : Form k :=
  ⟨a.base + b.base, a.cap + b.cap, Vector.ofFn fun i => a.weights[i.val] + b.weights[i.val]⟩

def join (a b : Form k) : Form k :=
  ⟨max a.base b.base, max a.cap b.cap,
    Vector.ofFn fun i => max a.weights[i.val] b.weights[i.val]⟩

def scale (n : Nat) (a : Form k) : Form k :=
  ⟨n * a.base, n * a.cap, Vector.ofFn fun i => n * a.weights[i.val]⟩

def dot (a : Form k) (xs : Vector Word k) (indices : List (Fin k)) : Nat :=
  indices.foldr (fun i acc => a.weights[i.val] * xs[i.val].val + acc) 0

def eval (a : Form k) (c : Nat) (xs : Vector Word k) : Nat :=
  a.base + a.cap * c + dot a xs (List.finRange k)

theorem mono (a : Form k) (xs : Vector Word k) (h : c ≤ d) : a.eval c xs ≤ a.eval d xs :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) _

@[simp] theorem eval_const (n c : Nat) (xs : Vector Word k) : (const n).eval c xs = n := by
  simp [eval, const, dot]
  induction List.finRange k <;> simp_all

@[simp] theorem eval_capacity (c : Nat) (xs : Vector Word k) : capacity.eval c xs = c := by
  simp [eval, capacity, dot]
  induction List.finRange k <;> simp_all

@[simp] theorem eval_operand (w : Operand k) (c : Nat) (xs : Vector Word k) :
    (operand w).eval c xs = (w.read xs).val := by
  cases w with
  | lit => simp [operand, Operand.read]
  | param i =>
    suffices h : ∀ is : List (Fin k), is.Nodup →
        dot (operand (.param i)) xs is = if i ∈ is then xs[i.val].val else 0 by
      simp [eval, h _ (List.nodup_finRange k), List.mem_finRange, Operand.read,
        show (operand (.param i)).base = 0 from rfl, show (operand (.param i)).cap = 0 from rfl]
    intro is nd
    induction is with
    | nil => simp [dot]
    | cons j js ih =>
      obtain ⟨absent, rest⟩ := List.nodup_cons.mp nd
      change (operand (.param i)).weights[j.val] * xs[j.val].val + dot _ _ js = _
      rw [ih rest]
      by_cases eq : j = i
      · subst j; simp [operand, absent]
      · simp [operand, eq, Ne.symm eq]

@[simp] theorem eval_add (a b : Form k) (c : Nat) (xs : Vector Word k) :
    (a.add b).eval c xs = a.eval c xs + b.eval c xs := by
  have h : ∀ is, dot (a.add b) xs is = dot a xs is + dot b xs is := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp [dot, add, Nat.add_mul] at *
      omega
  simp only [eval, h]
  simp only [add, Nat.add_mul]
  omega

@[simp] theorem eval_scale (n : Nat) (a : Form k) (c : Nat) (xs : Vector Word k) :
    (a.scale n).eval c xs = n * a.eval c xs := by
  have h : ∀ is, dot (a.scale n) xs is = n * dot a xs is := by
    intro is
    induction is with
    | nil => simp [dot]
    | cons i is ih =>
      simp [dot, scale, Nat.mul_add, Nat.mul_assoc] at *
      exact ih
  simp only [eval, h]
  simp only [scale, Nat.mul_add, Nat.mul_assoc]

theorem eval_join (a b : Form k) (c : Nat) (xs : Vector Word k) :
    max (a.eval c xs) (b.eval c xs) ≤ (a.join b).eval c xs := by
  have h : ∀ is, max (dot a xs is) (dot b xs is) ≤ dot (a.join b) xs is := by
    intro is
    induction is with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      simp only [dot, List.foldr_cons] at *
      have left := Nat.mul_le_mul_right xs[i.val].val
        (show a.weights[i.val] ≤ (a.join b).weights[i.val] by simp [join]; omega)
      have right := Nat.mul_le_mul_right xs[i.val].val
        (show b.weights[i.val] ≤ (a.join b).weights[i.val] by simp [join]; omega)
      omega
  have left := Nat.mul_le_mul_right c (Nat.le_max_left a.cap b.cap)
  have right := Nat.mul_le_mul_right c (Nat.le_max_right a.cap b.cap)
  have dots := h (List.finRange k)
  simp only [eval, join] at *
  omega

/-- Substitute the worst possible successor capacity in a continuation. -/
def after (a extra : Form k) : Form k := a.add (extra.scale a.cap)

@[simp] theorem eval_after (a extra : Form k) (c : Nat) (xs : Vector Word k) :
    (a.after extra).eval c xs = a.eval (c + extra.eval c xs) xs := by
  rw [after, eval_add, eval_scale]
  simp only [eval, Nat.mul_add]
  omega

def pass (a : Form j) (args : Vector (Operand k) j) : Form k :=
  (List.finRange j).foldr (fun i acc =>
    if a.weights[i.val] = 0 then acc else
      ((operand args[i.val]).scale a.weights[i.val]).add acc)
    ⟨a.base, a.cap, Vector.replicate k 0⟩

@[simp] theorem eval_pass (a : Form j) (args : Vector (Operand k) j)
    (c : Nat) (xs : Vector Word k) :
    (a.pass args).eval c xs = a.eval c (args.map (Operand.read xs)) := by
  unfold pass
  conv => rhs; unfold eval
  generalize List.finRange j = is
  induction is with
  | nil =>
    simp [eval, dot]
    induction List.finRange k <;> simp_all
  | cons i is ih =>
    simp only [List.foldr_cons]
    split
    · rename_i zero
      simp [ih, dot, zero]
    rw [eval_add, eval_scale, eval_operand, ih]
    simp [dot, Nat.add_left_comm]

private def term (n : Nat) (name : String) : List String :=
  if n == 0 then [] else [if n == 1 then name else s!"{n}*{name}"]

def prettyWith (a : Form k) (names : List String) (capName : String) : String :=
  let vars := term a.cap capName ++ (a.weights.toList.zip names).flatMap fun (n, x) => term n x
  String.intercalate " + " (vars ++ if vars.isEmpty || a.base != 0 then [toString a.base] else [])

def pretty (a : Form k) (names : List String) : String :=
  a.prettyWith names (if names.contains "capacity" then "capacity(owner)" else "capacity")

def dominated (a b : Form k) : Bool :=
  decide (a.base ≤ b.base) && decide (a.cap ≤ b.cap) &&
    (List.finRange k).all (fun i => decide (a.weights[i.val] ≤ b.weights[i.val]))

theorem eval_le_of_dominated {a b : Form k} (h : dominated a b = true)
    (c : Nat) (xs : Vector Word k) : a.eval c xs ≤ b.eval c xs := by
  simp only [dominated, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨base, cap⟩, weights⟩ := h
  have hw : (a.join b).weights = b.weights := by
    apply Vector.ext
    intro i hi
    simpa [Form.join] using Nat.max_eq_right (weights ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩))
  have hj : a.join b = b := by
    cases b
    simp_all [Form.join, Nat.max_eq_right]
  have bound := Form.eval_join a b c xs
  rw [hj] at bound
  exact (Nat.max_le.mp bound).1

end Form
end V.Linear
