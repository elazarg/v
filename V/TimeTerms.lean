import V.TimeAtom

namespace V.Linear.Terms

variable {k : Nat}

/-- Consume one matching coefficient, so even duplicate keys cannot
    spend the same allowance twice during comparison. -/
private def pull (p : Cross k) : Terms k → Nat × Terms k
  | [] => (0, [])
  | (q, n) :: ts =>
    if p = q then (n, ts)
    else
      let (m, rest) := pull p ts
      (m, (q, n) :: rest)

/-- Merging two lists with distinct keys preserves distinctness. -/
private def merge (f : Cross k → Nat → Nat → Nat) : Terms k → Terms k → Terms k
  | [], b => b
  | (p, n) :: a, b =>
    let (m, rest) := pull p b
    (p, f p n m) :: merge f a rest

def add (a b : Terms k) : Terms k := merge (fun _ => (· + ·)) a b

def join (a b : Terms k) : Terms k := merge (fun _ => max) a b

/-- Both components see the same words but split the capacity.
    Every term containing capacity can share its coefficient. -/
private def shared : Cross k → Nat → Nat → Nat
  | (.param _, .param _) => (· + ·)
  | _ => max

def together (a b : Terms k) : Terms k := merge shared a b

def dominated : Terms k → Terms k → Bool
  | [], _ => true
  | (p, n) :: a, b =>
    let (m, rest) := pull p b
    decide (n ≤ m) && dominated a rest

private def value (p : Cross k) (c : Nat) (xs : Vector Word k) :=
  p.1.eval c xs * p.2.eval c xs

private theorem eval_cons (p : Cross k) (n : Nat) (ts : Terms k) (c : Nat) (xs : Vector Word k) :
    eval ((p, n) :: ts) c xs = n * value p c xs + eval ts c xs := by
  simp [eval, value, Nat.mul_assoc]

private theorem eval_pull (p : Cross k) (ts : Terms k) (c : Nat) (xs : Vector Word k) :
    eval ts c xs = (pull p ts).1 * value p c xs + eval (pull p ts).2 c xs := by
  induction ts with
  | nil => simp [pull]
  | cons t ts ih =>
    obtain ⟨q, n⟩ := t
    by_cases h : p = q
    · subst q; simp [pull, eval_cons]
    · simp only [pull, h, ↓reduceIte, eval_cons]
      rw [ih, Nat.add_left_comm]

@[simp] theorem eval_add (a b : Terms k) (c : Nat) (xs : Vector Word k) :
    eval (add a b) c xs = eval a c xs + eval b c xs := by
  unfold add
  induction a generalizing b with
  | nil => simp [eval, merge]
  | cons t a ih =>
    obtain ⟨p, n⟩ := t
    simp only [merge, eval_cons, ih, Nat.add_mul]
    rw [eval_pull p b]
    omega

theorem eval_join (a b : Terms k) (c : Nat) (xs : Vector Word k) :
    max (eval a c xs) (eval b c xs) ≤ eval (join a b) c xs := by
  unfold join
  induction a generalizing b with
  | nil => simp [eval, merge]
  | cons t a ih =>
    obtain ⟨p, n⟩ := t
    simp only [merge, eval_cons]
    rw [eval_pull p b]
    obtain ⟨left, right⟩ := Nat.max_le.mp (ih (pull p b).2)
    exact Nat.max_le.mpr
      ⟨Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) left,
       Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) right⟩

private theorem weighted_le (n m : Nat) {x y z : Nat} (h : x + y ≤ z) :
    n * x + m * y ≤ max n m * z := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))

private theorem shared_le (p : Cross k) (n m x y c : Nat) (xs : Vector Word k) (h : x + y ≤ c) :
    n * value p x xs + m * value p y xs ≤ shared p n m * value p c xs := by
  rcases p with ⟨_ | i, _ | j⟩ <;> simp only [shared, value, Atom.eval]
  · apply weighted_le
    apply Nat.le_trans _ (Nat.mul_le_mul_right c h)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  · apply weighted_le
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h
  · apply weighted_le
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ h
  · simp [Nat.add_mul]

theorem eval_together (a b : Terms k) (x y c : Nat) (xs : Vector Word k) (h : x + y ≤ c) :
    eval a x xs + eval b y xs ≤ eval (together a b) c xs := by
  unfold together
  induction a generalizing b with
  | nil =>
    change 0 + eval b y xs ≤ eval b c xs
    rw [Nat.zero_add]
    exact mono b xs (by omega)
  | cons t a ih =>
    obtain ⟨p, n⟩ := t
    simp only [merge, eval_cons]
    rw [eval_pull p b]
    have head := shared_le p n (pull p b).1 x y c xs h
    have tail := ih (pull p b).2
    omega

theorem eval_le_of_dominated {a b : Terms k} (h : dominated a b = true)
    (c : Nat) (xs : Vector Word k) : eval a c xs ≤ eval b c xs := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons t a ih =>
    obtain ⟨p, n⟩ := t
    simp only [dominated, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eval_cons, eval_pull p b]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h.1) (ih h.2)

end V.Linear.Terms
