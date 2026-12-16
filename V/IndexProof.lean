import V.PoolSyntax

namespace V.Borrow.Indexed

structure Location (scope : Nat → Type) where
  cost : Nat
  read : {n : Nat} → scope n → Fin n

abbrev Address (d : Nat) := Location (fun n => Fin (n / d))

/- For every live cursor i < n / d, write n = d*i + s + d.
   The cursor i and the slack s range independently over all naturals.
   A difference of affine forms is everywhere nonnegative exactly when
   each coefficient (including the constant) is nonnegative. -/
private structure Form where
  cursor : Nat
  slack : Nat
  constant : Nat

private def lengthForm (d : Nat) : Form := ⟨d, 1, d⟩

private def Form.eval (a : Form) (i s : Nat) : Nat :=
  a.cursor * i + a.slack * s + a.constant

private def Form.add (a b : Form) : Form :=
  ⟨a.cursor + b.cursor, a.slack + b.slack, a.constant + b.constant⟩

private def Form.sub (a b : Form) : Form :=
  ⟨a.cursor - b.cursor, a.slack - b.slack, a.constant - b.constant⟩

private def Form.scale (a : Form) (k : Nat) : Form :=
  ⟨k * a.cursor, k * a.slack, k * a.constant⟩

private abbrev Form.below (a b : Form) : Prop :=
  a.cursor ≤ b.cursor ∧ a.slack ≤ b.slack ∧ a.constant ≤ b.constant

private theorem Form.mono {a b : Form} (h : a.below b) (i s : Nat) :
    a.eval i s ≤ b.eval i s :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right i h.1)
    (Nat.mul_le_mul_right s h.2.1)) h.2.2

private theorem Form.eval_add (a b : Form) (i s : Nat) :
    (a.add b).eval i s = a.eval i s + b.eval i s := by
  simp only [eval, add, Nat.add_mul]
  omega

private theorem Form.eval_sub {a b : Form} (h : b.below a) (i s : Nat) :
    (a.sub b).eval i s = a.eval i s - b.eval i s := by
  have eq : (a.sub b).add b = a := by
    simp [sub, add, Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2.1,
      Nat.sub_add_cancel h.2.2]
  have := (a.sub b).eval_add b i s
  rw [eq] at this
  omega

private theorem Form.eval_scale (a : Form) (k i s : Nat) :
    (a.scale k).eval i s = k * a.eval i s := by
  simp [eval, scale, Nat.mul_add, Nat.mul_assoc]

/-- Execution follows the source tree using natural arithmetic. Names
    are resolved during checking, leaving just one cursor and length. -/
def addressValue (i n : Nat) : IndexExpr → Nat
  | .lit k => k
  | .var _ => i
  | .length _ => n
  | .add a b => addressValue i n a + addressValue i n b
  | .sub a b => addressValue i n a - addressValue i n b
  | .mul a b => addressValue i n a * addressValue i n b
  | .div a d => addressValue i n a / d

def addressCost : IndexExpr → Nat
  | .lit _ | .var _ | .length _ => 1
  | .add a b | .sub a b | .mul a b => addressCost a + addressCost b + 1
  | .div a _ => addressCost a + 2

private structure Checked (d : Nat) (e : IndexExpr) where
  form : Form
  exactEval : ∀ i s, addressValue i ((lengthForm d).eval i s) e = form.eval i s

private def check (cursor array : String) (d : Nat) :
    (e : IndexExpr) → Except String (Checked d e)
  | .lit k => .ok ⟨⟨0, 0, k⟩, by simp [addressValue, Form.eval]⟩
  | .var name => do
    unless name == cursor do throw s!"unknown index '{name}', expected cursor '{cursor}'"
    return ⟨⟨1, 0, 0⟩, by simp [addressValue, Form.eval]⟩
  | .length name => do
    unless name == array do throw s!"'{name}' is not the indexed array '{array}'"
    return ⟨lengthForm d, by intros; rfl⟩
  | .add a b => do
    let x ← check cursor array d a
    let y ← check cursor array d b
    return ⟨x.form.add y.form, by
      intros
      rw [addressValue, x.exactEval, y.exactEval, Form.eval_add]⟩
  | .sub a b => do
    let x ← check cursor array d a
    let y ← check cursor array d b
    if h : y.form.below x.form then
      return ⟨x.form.sub y.form, by
        intros
        rw [addressValue, x.exactEval, y.exactEval, Form.eval_sub h]⟩
    else throw "index subtraction may underflow"
  | .mul (.lit k) b => do
    let y ← check cursor array d b
    return ⟨y.form.scale k, by
      intros
      rw [addressValue, addressValue, y.exactEval, Form.eval_scale]⟩
  | .mul a (.lit k) => do
    let x ← check cursor array d a
    return ⟨x.form.scale k, by
      intros
      rw [addressValue, addressValue, x.exactEval, Form.eval_scale, Nat.mul_comm]⟩
  | .mul _ _ => .error "index multiplication requires a literal factor"
  | .div _ _ => .error "index division is only supported in an ascent probe"

private theorem inBounds {d n : Nat} (positive : 0 < d) {e : IndexExpr}
    (x : Checked d e) (h : (x.form.add ⟨0, 0, 1⟩).below (lengthForm d))
    (i : Fin (n / d)) : addressValue i.val n e < n := by
  have hi : (i.val + 1) * d ≤ n := (Nat.le_div_iff_mul_le positive).mp i.isLt
  let s := n - (i.val + 1) * d
  have len : (lengthForm d).eval i.val s = n := by
    simp only [Form.eval, lengthForm, Nat.one_mul, s, Nat.add_mul, Nat.mul_comm i.val d] at *
    omega
  have bound := Form.mono h i.val s
  rw [Form.eval_add, ← x.exactEval, len] at bound
  simpa [Form.eval, Nat.lt_iff_add_one_le] using bound

def compileAddress (cursor array : String) (d : Nat) (positive : 0 < d)
    (expr : IndexExpr) : Except String (Address d) := do
  let x ← check cursor array d expr
  if h : (x.form.add ⟨0, 0, 1⟩).below (lengthForm d) then
    return { cost := addressCost expr, read := fun {n} i => ⟨addressValue i.val n expr, inBounds positive x h i⟩ }
  else throw s!"index may be out of bounds for '{array}'"

theorem compileAddress_spec {cursor array : String} {d : Nat} {pos : 0 < d}
    {e : IndexExpr} {a : Address d} (ok : compileAddress cursor array d pos e = .ok a) :
    a.cost = addressCost e ∧ ∀ {n : Nat} (i : Fin (n / d)),
      (a.read i).val = addressValue i.val n e := by
  unfold compileAddress at ok
  cases h : check cursor array d e with
  | error => rw [h] at ok; contradiction
  | ok x =>
    simp only [h, bind, Except.bind] at ok
    split at ok
    · cases ok; exact ⟨rfl, fun _ => rfl⟩
    · contradiction

inductive Direction where
  | down | up

/-- In one-based coordinates each advance at least doubles the index
    on descent or at least halves it on ascent. -/
def Direction.Advances : Direction → Nat → Nat → Prop
  | .down, i, j => 2 * i + 1 ≤ j
  | .up, i, j => 2 * (j + 1) ≤ i + 1

abbrev Successor (dir : Direction) {n : Nat} (i : Fin n) :=
  {j : Fin n // dir.Advances i.val j.val}

/-- Only a successful probe introduces a usable address. -/
structure Candidate (dir : Direction) where
  cost : Nat
  probe : {n : Nat} → (i : Fin n) → Option (Successor dir i)

private theorem progress {e : IndexExpr} (x : Checked 1 e)
    (h : Form.below ⟨2, 0, 1⟩ x.form) {n : Nat} (i : Fin n) :
    2 * i.val + 1 ≤ addressValue i.val n e := by
  let s := n - (i.val + 1)
  have len : (lengthForm 1).eval i.val s = n := by
    simp only [Form.eval, lengthForm, Nat.one_mul, s]
    omega
  have bound := Form.mono h i.val s
  rw [← x.exactEval, len] at bound
  simpa [Form.eval] using bound

def compileCandidate (cursor array : String) (expr : IndexExpr) :
    Except String (Candidate .down) := do
  let x ← check cursor array 1 expr
  if h : Form.below ⟨2, 0, 1⟩ x.form then
    return ⟨addressCost expr, fun {n} i =>
      if inside : addressValue i.val n expr < n then
        some ⟨⟨_, inside⟩, progress x h i⟩
      else none⟩
  else throw "descent requires a successor at least 2 * cursor + 1"

/-- The root has no parent. Check it before evaluating the subtraction. -/
private def parent (d : Nat) (h : 2 ≤ d) {n : Nat} (i : Fin n) :
    Option (Successor .up i) :=
  if root : i.val = 0 then none
  else
    let j := (i.val - 1) / d
    have bound : j * 2 ≤ i.val - 1 :=
      Nat.le_trans (Nat.mul_le_mul_left j h) (Nat.div_mul_le_self _ d)
    some ⟨⟨j, by omega⟩, by change 2 * (j + 1) ≤ i.val + 1; omega⟩

def compileParent (cursor : String) (expr : IndexExpr) :
    Except String (Candidate .up) := do
  let .div (.sub (.var name) (.lit 1)) d := expr
    | throw s!"ascent requires ({cursor} - 1) / d with a literal divisor d ≥ 2"
  unless name == cursor do throw s!"unknown index '{name}', expected cursor '{cursor}'"
  if h : 2 ≤ d then return ⟨addressCost expr, parent d h⟩
  else throw "ascent requires a divisor of at least 2"

end V.Borrow.Indexed
