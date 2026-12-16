import V.Syntax

namespace V

namespace Cost

/-- Substitute n + cut for the size parameter. -/
def shift (cut : Nat) : Cost → Cost
  | .param => .add .param (.lit cut)
  | .bits k => .bits (cut + k)
  | .lit k => .lit k
  | .add a b => .add (shift cut a) (shift cut b)
  | .mul a b => .mul (shift cut a) (shift cut b)

theorem eval_shift (a : Cost) (cut n : Nat) :
    (shift cut a).eval n = a.eval (n + cut) := by
  induction a <;> simp_all [shift, eval, Nat.add_assoc]

theorem eval_mono (c : Cost) {m n : Nat} (h : m ≤ n) :
    c.eval m ≤ c.eval n := by
  induction c with
  | lit => exact Nat.le_refl _
  | param => exact h
  | bits k =>
    apply Nat.add_le_add_right
    by_cases hm : m + k = 0
    · simp [hm]
    exact (Nat.le_log2 (by omega : n + k ≠ 0)).mpr
      (Nat.le_trans (Nat.log2_self_le hm) (Nat.add_le_add_right h k))
  | add _ _ ha hb => exact Nat.add_le_add ha hb
  | mul _ _ ha hb => exact Nat.mul_le_mul ha hb

end Cost

/-- Coefficients in order of increasing degree. An absent coefficient is zero. -/
private abbrev Coeffs := List Nat

private def Coeffs.add : Coeffs → Coeffs → Coeffs
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: Coeffs.add xs ys

private def Coeffs.scale (k : Nat) (xs : Coeffs) : Coeffs :=
  xs.map (k * ·)

private def Coeffs.mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | x :: xs, ys => (Coeffs.scale x ys).add (0 :: Coeffs.mul xs ys)

private def Coeffs.eval (n : Nat) : Coeffs → Nat
  | [] => 0
  | x :: xs => x + n * Coeffs.eval n xs

private theorem Coeffs.eval_add (n : Nat) (xs ys : Coeffs) :
    (xs.add ys).eval n = xs.eval n + ys.eval n := by
  induction xs generalizing ys with
  | nil => simp [Coeffs.add, Coeffs.eval]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Coeffs.add, Coeffs.eval]
    | cons y ys =>
      simp only [Coeffs.add, Coeffs.eval, ih, Nat.mul_add]
      ac_rfl

private theorem Coeffs.eval_scale (n k : Nat) (xs : Coeffs) :
    (xs.scale k).eval n = k * xs.eval n := by
  induction xs with
  | nil => simp [Coeffs.scale, Coeffs.eval]
  | cons x xs ih =>
    change k * x + n * Coeffs.eval n (Coeffs.scale k xs) = k * (x + n * Coeffs.eval n xs)
    rw [ih, Nat.mul_add]
    ac_rfl

private theorem Coeffs.eval_mul (n : Nat) (xs ys : Coeffs) :
    (xs.mul ys).eval n = xs.eval n * ys.eval n := by
  induction xs with
  | nil => simp [Coeffs.mul, Coeffs.eval]
  | cons x xs ih =>
    simp only [Coeffs.mul, Coeffs.eval_add, Coeffs.eval_scale, Coeffs.eval,
      ih, Nat.zero_add, Nat.add_mul, Nat.mul_assoc]

/-- Multiplying by the size parameter shifts the coefficient list.
    Reuse its tail instead of scaling the entire list by zero and one
    at every level of a nested repeat. -/
private def Coeffs.product (xs ys : Coeffs) : Coeffs :=
  if xs = [0, 1] then 0 :: ys else xs.mul ys

private theorem Coeffs.eval_product (n : Nat) (xs ys : Coeffs) :
    (xs.product ys).eval n = xs.eval n * ys.eval n := by
  unfold Coeffs.product
  split
  · subst xs
    simp [Coeffs.eval]
  · exact Coeffs.eval_mul ..

private def Coeffs.le : Coeffs → Coeffs → Bool
  | [], _ => true
  | x :: xs, [] => (x == 0) && Coeffs.le xs []
  | x :: xs, y :: ys => (x ≤ y) && Coeffs.le xs ys

private theorem Coeffs.eval_le {xs ys : Coeffs} (h : xs.le ys = true) (n : Nat) :
    xs.eval n ≤ ys.eval n := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [Coeffs.le, Bool.and_eq_true, beq_iff_eq] at h
      simpa [Coeffs.eval, h.1] using Nat.mul_le_mul_left n (ih h.2)
    | cons y ys =>
      simp only [Coeffs.le, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.add_le_add h.1 (Nat.mul_le_mul_left n (ih h.2))

private def Coeffs.join : Coeffs → Coeffs → Coeffs
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => max x y :: Coeffs.join xs ys

private theorem Coeffs.le_refl (xs : Coeffs) : xs.le xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Coeffs.le, ih]

private theorem Coeffs.le_join_left (xs ys : Coeffs) : xs.le (xs.join ys) = true := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Coeffs.le_refl _
    | cons y ys => simp [Coeffs.le, Coeffs.join, Nat.le_max_left, ih]

private theorem Coeffs.join_comm (xs ys : Coeffs) : xs.join ys = ys.join xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [Coeffs.join, Nat.max_comm x y, ih]

private def Coeffs.horner : Coeffs → Cost
  | [] => .lit 0
  | k :: rest =>
    match Coeffs.horner rest with
    | .lit 0 => .lit k
    | tail =>
      let product := match tail with
        | .lit 1 => Cost.param
        | _ => Cost.mul .param tail
      if k == 0 then product else .add (.lit k) product

private theorem Coeffs.eval_horner (xs : Coeffs) (n : Nat) :
    (xs.horner).eval n = xs.eval n := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [Coeffs.horner, Coeffs.eval, ← ih]
    cases h : Coeffs.horner rest with
    | lit value =>
      cases value with
      | zero => simp [Cost.eval]
      | succ value =>
        cases value <;> by_cases hk : k = 0 <;> simp [Cost.eval, hk]
    | param | bits _ => by_cases hk : k = 0 <;> simp [Cost.eval, hk]
    | add a b => by_cases hk : k = 0 <;> simp [Cost.eval, hk]
    | mul a b => by_cases hk : k = 0 <;> simp [Cost.eval, hk]

private def Coeffs.terms (size : String) : Coeffs → Nat → List String → List String
  | [], _, terms => terms
  | coefficient :: rest, degree, terms =>
    let nextTerms :=
      match coefficient, degree with
      | 0, _ => terms
      | k, 0 => toString k :: terms
      | k, d + 1 =>
        let power := String.intercalate "*" (List.replicate (d + 1) size)
        let term := if k == 1 then power else toString k ++ "*" ++ power
        term :: terms
    Coeffs.terms size rest (degree + 1) nextTerms

/- A sparse outer polynomial indexes the ordinary size polynomials by
   products of bit lengths. Each key is a sorted list of size offsets.
   Thus n*bits(n) and bits(n)*n accumulate in the same coefficient. -/
private structure Key where
  -- Compare degrees before traversing potentially long common prefixes.
  degree : Nat
  offsets : List Nat
  size : offsets.length = degree
  sorted : offsets.Pairwise (· ≤ ·)
  deriving DecidableEq

private def Key.unit : Key := ⟨0, [], rfl, .nil⟩
private def Key.bit (k : Nat) : Key := ⟨1, [k], rfl, by simp⟩

private abbrev Terms := List (Key × Coeffs)

namespace Terms

private def factor (n : Nat) (key : List Nat) : Nat :=
  (key.map (fun k => Nat.log2 (n+k) + 1)).prod

/-- Both arguments are already sorted. A merge keeps equal offsets
    with their multiplicity and can reuse the unconsumed suffix. -/
private def merge (a b : List Nat) : List Nat :=
  match a, b with
  | [], _ => b
  | _, [] => a
  | _, _ => a.merge b

private theorem merge_eq (a b : List Nat) : merge a b = a.merge b := by
  cases a <;> cases b <;> simp [merge]

private def factors (a b : Key) : Key where
  degree := a.degree + b.degree
  offsets := merge a.offsets b.offsets
  size := by simp [merge_eq, a.size, b.size]
  sorted := by
    rw [merge_eq]
    have h := List.pairwise_merge (le := fun x y : Nat => decide (x ≤ y))
      (by simp; omega) (by simp; omega) a.offsets b.offsets
      (by simpa using a.sorted) (by simpa using b.sorted)
    simpa using h

private theorem factor_mul (n : Nat) (a b : Key) :
    factor n (factors a b).offsets = factor n a.offsets * factor n b.offsets := by
  have perm := (List.merge_perm_append (fun x y : Nat => decide (x ≤ y))
    (xs := a.offsets) (ys := b.offsets)).map (fun k => Nat.log2 (n+k) + 1)
  have prod : ∀ {xs ys : List Nat}, xs.Perm ys → xs.prod = ys.prod := by
    intro xs ys hp
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.prod_cons]; ac_rfl
    | trans _ _ h g => exact h.trans g
  unfold factor factors
  simp only [merge_eq, prod perm, List.map_append, List.prod_append]

private def value (n : Nat) : Terms → Nat
  | [] => 0
  | (key, xs) :: rest => factor n key.offsets * xs.eval n + value n rest

private def take (key : Key) : Terms → Coeffs × Terms
  | [] => ([], [])
  | (k, xs) :: rest =>
    if key = k then (xs, rest)
    else let (ys, tail) := take key rest; (ys, (k, xs) :: tail)

private theorem take_value (n : Nat) (key : Key) (ts : Terms) :
    value n ts = factor n key.offsets * (take key ts).1.eval n + value n (take key ts).2 := by
  induction ts with
  | nil => simp [value, take, Coeffs.eval]
  | cons pair ts ih =>
    obtain ⟨k, xs⟩ := pair
    by_cases h : key = k
    · subst key; simp [take, value]
    simp only [take, ite_eq_right h, value]
    omega

private def combine (op : Coeffs → Coeffs → Coeffs) : Terms → Terms → Terms
  | [], ys => ys
  | (k,x) :: xs, ys =>
    let (y, rest) := take k ys
    (k, op x y) :: combine op xs rest

private theorem value_add (n : Nat) (xs ys : Terms) :
    value n (combine Coeffs.add xs ys) = value n xs + value n ys := by
  induction xs generalizing ys with
  | nil => simp [combine, value]
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    simp only [combine, value, Coeffs.eval_add, Nat.mul_add, ih]
    have := take_value n k ys
    omega

private def scale (k : Key) (x : Coeffs) (ys : Terms) : Terms :=
  ys.map fun (l, y) => (factors k l, x.product y)

private theorem value_scale (n : Nat) (k : Key) (x : Coeffs) (ys : Terms) :
    value n (scale k x ys) = factor n k.offsets * x.eval n * value n ys := by
  induction ys with
  | nil => simp [value, scale]
  | cons pair ys ih =>
    obtain ⟨l,y⟩ := pair
    simp only [scale, List.map_cons, value, factor_mul, Coeffs.eval_product, Nat.mul_add] at *
    rw [ih]
    ac_rfl

private def mul : Terms → Terms → Terms
  | [], _ => []
  | (k,x) :: xs, ys => combine Coeffs.add (scale k x ys) (mul xs ys)

private theorem value_mul (n : Nat) (xs ys : Terms) :
    value n (mul xs ys) = value n xs * value n ys := by
  induction xs with
  | nil => simp [mul, value]
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    simp [mul, value_add, value_scale, ih, value, Nat.add_mul]

/-- Multiplication by one monomial shifts every factor key by the
    same multiset. Distinct keys stay distinct, so no collection pass
    is needed. This is the usual case for a loop limit on either side. -/
private def multiply (xs ys : Terms) : Terms :=
  match xs, ys with
  | [(k,x)], _ => scale k x ys
  | _, [(k,y)] => scale k y xs
  | _, _ => mul xs ys

private theorem value_multiply (n : Nat) (xs ys : Terms) :
    value n (multiply xs ys) = value n xs * value n ys := by
  unfold multiply
  split <;> simp only [value_scale, value_mul, value, Nat.add_zero] <;> ac_rfl

private def le : Terms → Terms → Bool
  | [], _ => true
  | (k,x) :: xs, ys =>
    let (y, rest) := take k ys
    x.le y && le xs rest

private theorem le_sound (n : Nat) {xs ys : Terms} (h : le xs ys) : value n xs ≤ value n ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    simp only [le, Bool.and_eq_true] at h
    rw [take_value n k ys, value]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Coeffs.eval_le h.1 n)) (ih h.2)

private theorem join_sound (n : Nat) (xs ys : Terms) :
    let z := value n (combine Coeffs.join xs ys)
    value n xs ≤ z ∧ value n ys ≤ z := by
  induction xs generalizing ys with
  | nil => simp [combine, value]
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    let y := (take k ys).1
    have a := Nat.mul_le_mul_left (factor n k.offsets) (Coeffs.eval_le (Coeffs.le_join_left x y) n)
    have b := Nat.mul_le_mul_left (factor n k.offsets) (Coeffs.eval_le (Coeffs.le_join_left y x) n)
    rw [Coeffs.join_comm y] at b
    simp only [combine, value]
    rw [take_value n k ys]
    exact ⟨Nat.add_le_add a (ih _).1, Nat.add_le_add b (ih _).2⟩

private def expand : Cost → Terms
  | .lit k => [(Key.unit, [k])]
  | .param => [(Key.unit, [0,1])]
  | .bits k => [(Key.bit k, [1])]
  | .add a b => combine Coeffs.add (expand a) (expand b)
  | .mul a b => multiply (expand a) (expand b)

private theorem value_expand (c : Cost) (n : Nat) : value n (expand c) = c.eval n := by
  induction c <;> simp [expand, value, factor, Key.unit, Key.bit, Coeffs.eval, Cost.eval, value_add, value_multiply, *]

private def product (x : Cost) : List Nat → Cost
  | [] => x
  | k :: ks => .mul (.bits k) (product x ks)

private def contract : Terms → Cost
  | [] => .lit 0
  | (k,x) :: rest =>
    let first := product x.horner k.offsets
    match contract rest with
    | .lit 0 => first
    | tail => .add first tail

private theorem eval_contract (ts : Terms) (n : Nat) : (contract ts).eval n = value n ts := by
  have prod (key : List Nat) (x : Cost) : (product x key).eval n = factor n key * x.eval n := by
    induction key with
    | nil => simp [product, factor]
    | cons k ks ih => simp [product, Cost.eval, ih, factor, Nat.mul_assoc]
  induction ts with
  | nil => rfl
  | cons pair ts ih =>
    obtain ⟨k,x⟩ := pair
    simp only [contract, value, ← ih]
    cases h : contract ts with
    | lit v => cases v <;> simp [Cost.eval, prod, Coeffs.eval_horner]
    | _ => simp [Cost.eval, prod, Coeffs.eval_horner]

end Terms

/-- One group of width d can be funded by charging the rounded-up
    per-element price at each of its d positions. -/
theorem Cost.round_up (c : Nat) {d : Nat} (pos : 0 < d) :
    c ≤ d * ((c + d - 1) / d) := by
  have := Nat.div_add_mod (c + d - 1) d
  have := Nat.mod_lt (c + d - 1) pos
  omega

/-- Round once per coefficient after collecting like terms. This works
    for nested scans with a size-dependent visit price, including bits. -/
def Cost.groupRate (c : Cost) (d : Nat) : Cost :=
  Terms.contract ((Terms.expand c).map fun (key, xs) =>
    (key, xs.map fun x => (x + d - 1) / d))

theorem Cost.group_paid (c : Cost) {d : Nat} (pos : 0 < d) (n : Nat) :
    n / d * c.eval n ≤ n * (c.groupRate d).eval n := by
  have large : c.eval n ≤ d * (c.groupRate d).eval n := by
    have coeff (xs : Coeffs) :
        xs.eval n ≤ d * Coeffs.eval n (xs.map fun x => (x + d - 1) / d) := by
      induction xs with
      | nil => simp [Coeffs.eval]
      | cons x xs ih =>
        simp only [List.map_cons, Coeffs.eval, Nat.mul_add, Nat.mul_left_comm d n]
        exact Nat.add_le_add (round_up x pos) (Nat.mul_le_mul_left _ ih)
    rw [groupRate, Terms.eval_contract, ← Terms.value_expand c n]
    induction Terms.expand c with
    | nil => simp [Terms.value]
    | cons pair rest ih =>
      obtain ⟨k, xs⟩ := pair
      simp only [List.map_cons, Terms.value, Nat.mul_add, Nat.mul_left_comm d (Terms.factor n k.offsets)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (coeff xs)) ih
  exact Nat.le_trans (Nat.mul_le_mul_left (n / d) large)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..))

open Terms in
def Cost.normalize (c : Cost) := contract (expand c)

theorem Cost.eval_normalize (c : Cost) (n : Nat) : c.normalize.eval n = c.eval n := by
  rw [Cost.normalize, Terms.eval_contract, Terms.value_expand]

def Cost.le (a b : Cost) := Terms.le (Terms.expand a) (Terms.expand b)

theorem Cost.le_sound {a b : Cost} (h : a.le b = true) (n : Nat) :
    a.eval n ≤ b.eval n := by
  simpa only [Terms.value_expand] using Terms.le_sound n h

def Cost.join (a b : Cost) : Cost :=
  Terms.contract (Terms.combine Coeffs.join (Terms.expand a) (Terms.expand b))

theorem Cost.le_join_left (a b : Cost) (n : Nat) : a.eval n ≤ (a.join b).eval n := by
  rw [Cost.join, Terms.eval_contract, ← Terms.value_expand a n]
  exact (Terms.join_sound n _ _).1

theorem Cost.le_join_right (a b : Cost) (n : Nat) : b.eval n ≤ (a.join b).eval n := by
  rw [Cost.join, Terms.eval_contract, ← Terms.value_expand b n]
  exact (Terms.join_sound n _ _).2

def Cost.prettyAt (c : Cost) (size : String) : String :=
  let terms := ((Terms.expand c).mergeSort fun a b => a.1.degree ≥ b.1.degree).flatMap fun (key, xs) =>
    let suffix := key.offsets.map fun k => if k == 0 then s!"bits({size})" else s!"bits({size} + {k})"
    (xs.terms size 0 []).map fun term =>
      String.intercalate "*" ((if term == "1" && !suffix.isEmpty then [] else [term]) ++ suffix)
  match terms with
  | [] => "0"
  | _ => String.intercalate " + " terms

def Cost.pretty (c : Cost) : String := c.prettyAt "n"

#guard (Cost.mul (.add .param (.lit 1)) (.add .param (.lit 2))).pretty ==
  "n*n + 3*n + 2"
#guard (Cost.mul (.lit 0) .param).pretty == "0"
#guard (Cost.mul (.lit 0) .param).le (.lit 0)
#guard !(Cost.param.le (.lit 4))

example : (Cost.mul (.lit 0) .param).normalize = .lit 0 := rfl
example : (Cost.add .param (.lit 0)).normalize = .param := rfl
example : (Cost.mul (.add .param (.lit 1)) (.add .param (.lit 2))).normalize =
    .add (.lit 2) (.mul .param (.add (.lit 3) .param)) := rfl


end V
