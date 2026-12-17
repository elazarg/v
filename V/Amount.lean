import V.Resource

/-!
# Lower bounds on observable amounts

An amount is a constant floor plus the largest residual of any referenced
input. Each input occurs at most once in a generated amount. A call chain
can combine independent guarantees without retaining its expression tree.
-/
namespace V.Fact

inductive Dir where
  | fst | snd | inl | inr
  deriving Repr, DecidableEq, Ord

abbrev Path := List Dir

inductive Tree where
  | atom (n : Nat)
  | words (data : List (BitVec 32))
  | pair (a b : Tree)
  | inl (x : Tree)
  | inr (x : Tree)
  deriving Repr, DecidableEq

def Tree.get : Tree → Path → Nat
  | .atom n, [] => n
  | .words xs, [] => xs.length
  | .pair a _, .fst :: p => a.get p
  | .pair _ b, .snd :: p => b.get p
  | .inl x, .inl :: p | .inr x, .inr :: p => x.get p
  | _, _ => 0

def locate : Tree → Path → Option Tree
  | x, [] => some x
  | .pair x _, .fst :: p => locate x p
  | .pair _ y, .snd :: p => locate y p
  | .inl x, .inl :: p | .inr x, .inr :: p => locate x p
  | _, _ => none

structure Amount where
  floor : Nat
  refs : List (Path × Nat)
  deriving Repr, DecidableEq

namespace Amount

@[match_pattern] def lit (n : Nat) : Amount := ⟨n, []⟩
def ref (p : Path) (take give : Nat := 0) : Amount := ⟨give, [(p,take)]⟩

private def height (root : Tree) : List (Path × Nat) → Nat
  | [] => 0
  | (p,k) :: xs => max (root.get p - k) (height root xs)

def eval (root : Tree) (a : Amount) := a.floor + height root a.refs

@[simp] theorem eval_lit (root : Tree) (n : Nat) : (lit n).eval root = n := rfl

@[simp] theorem eval_ref (root : Tree) (p : Path) (a b : Nat) :
    (ref p a b).eval root = root.get p - a + b := by
  simp [ref, eval, height, Nat.add_comm]

theorem floor_le (root : Tree) (a : Amount) : a.floor ≤ a.eval root :=
  Nat.le_add_right ..

private def debit (xs : List (Path × Nat)) (n : Nat) :=
  xs.map fun (p,k) => (p,k+n)

private theorem height_debit (root : Tree) (xs : List (Path × Nat)) (n : Nat) :
    height root (debit xs n) = height root xs - n := by
  induction xs with
  | nil => simp [debit, height]
  | cons x xs ih =>
    obtain ⟨p,k⟩ := x
    simp only [debit, List.map_cons, height] at *
    omega

/-- Subtract with saturation at zero, then credit the result. -/
def shift (x : Amount) (take give : Nat) : Amount :=
  ⟨x.floor - take + give, debit x.refs (take - x.floor)⟩

@[simp] theorem eval_shift (root : Tree) (x : Amount) (take give : Nat) :
    (x.shift take give).eval root = x.eval root - take + give := by
  simp only [eval, shift, height_debit]
  omega

/-- The same composition law as sequential requests and refunds. -/
theorem shift_ref (p : Path) (a b c d : Nat) :
    let g := (Demand.ofGate a b).seq (.ofGate c d)
    (ref p a b).shift c d = ref p g.peak (g.remaining g.peak) := by
  rw [Demand.ofGate_seq]
  simp [shift, ref, debit, Demand.ofGate, Demand.remaining]
  omega

/-- Keep the strongest residual for each path in path order so equal
guarantees produce the same mark regardless of clause order. -/
private def insert (p : Path) (k : Nat) : List (Path × Nat) → List (Path × Nat)
  | [] => [(p,k)]
  | (q,d) :: xs =>
    if p = q then (p,min k d) :: xs
    else if compare p q = .lt then (p,k) :: (q,d) :: xs
    else (q,d) :: insert p k xs

private theorem height_insert (root : Tree) (p : Path) (k : Nat) (xs : List (Path × Nat)) :
    height root (insert p k xs) = max (root.get p - k) (height root xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q,d⟩ := x
    simp only [insert]
    split
    · subst q
      simp only [height]
      omega
    · split
      · rfl
      · simp only [height, ih]
        omega

private def merge : List (Path × Nat) → List (Path × Nat) → List (Path × Nat)
  | [], ys => ys
  | (p,k) :: xs, ys => insert p k (merge xs ys)

private theorem height_merge (root : Tree) (xs ys : List (Path × Nat)) :
    height root (merge xs ys) = max (height root xs) (height root ys) := by
  induction xs with
  | nil => simp [merge, height]
  | cons x xs ih =>
    obtain ⟨p,k⟩ := x
    simp only [merge, height_insert, height, ih, Nat.max_assoc]

/-- Align both sets of residuals to the larger floor. -/
def join (x y : Amount) : Amount :=
  ⟨max x.floor y.floor, merge (debit x.refs (y.floor - x.floor))
    (debit y.refs (x.floor - y.floor))⟩

@[simp] theorem eval_join (root : Tree) (x y : Amount) :
    (x.join y).eval root = max (x.eval root) (y.eval root) := by
  simp only [eval, join, height_merge, height_debit]
  omega

/-- Addition retains both floors and the larger residual. This is exact
when either summand is constant. -/
def addLower (x y : Amount) : Amount := ⟨x.floor + y.floor, merge x.refs y.refs⟩

theorem eval_addLower (root : Tree) (x y : Amount) :
    (x.addLower y).eval root ≤ x.eval root + y.eval root := by
  simp only [eval, addLower, height_merge]
  omega

def le (x y : Amount) : Bool :=
  decide (x.floor ≤ y.floor) && x.refs.all fun (p,k) =>
    y.refs.any fun (q,d) => decide (p = q ∧ d + x.floor ≤ k + y.floor)

private theorem height_ge (root : Tree) (p : Path) (k : Nat) {xs : List (Path × Nat)}
    (mem : (p,k) ∈ xs) : root.get p - k ≤ height root xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨q,d⟩ := x
    rcases List.mem_cons.mp mem with eq | here
    · cases eq
      exact Nat.le_max_left ..
    · exact Nat.le_trans (ih here) (Nat.le_max_right ..)

private theorem height_le (root : Tree) (xs : List (Path × Nat)) (n : Nat)
    (ok : ∀ p k, (p,k) ∈ xs → root.get p - k ≤ n) : height root xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨p,k⟩ := x
    exact Nat.max_le.mpr ⟨ok p k List.mem_cons_self,
      ih fun q d h => ok q d (List.mem_cons_of_mem _ h)⟩

theorem le_sound {x y : Amount} (ok : x.le y = true) (root : Tree) :
    x.eval root ≤ y.eval root := by
  simp only [le, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨floor,all⟩ := ok
  have bound : height root x.refs ≤ y.eval root - x.floor := by
    apply height_le
    intro p k here
    obtain ⟨⟨q,d⟩, mem, yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp all (p,k) here)
    simp only [decide_eq_true_eq] at yes
    obtain ⟨rfl,delta⟩ := yes
    have := height_ge root _ _ mem
    unfold eval
    omega
  have := y.floor_le root
  unfold eval at *
  omega

/-- A witness that isolates one input path, giving zero at all others. -/
private def witness (n : Nat) : Path → Tree
  | [] => .atom n
  | .fst :: p => .pair (witness n p) (.atom 0)
  | .snd :: p => .pair (.atom 0) (witness n p)
  | .inl :: p => .inl (witness n p)
  | .inr :: p => .inr (witness n p)

private theorem zero_get (q : Path) : (Tree.atom 0).get q = 0 := by
  cases q <;> rfl

private theorem witness_get (n : Nat) (p q : Path) :
    (witness n p).get q = if p = q then n else 0 := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons d p ih =>
    cases q with
    | nil => cases d <;> rfl
    | cons e q => cases d <;> cases e <;> simp [witness, Tree.get, ih, zero_get]

/-- Exact comparison for independent natural observations. A counterexample
needs at most one nonzero input. Correlations imposed by a particular owner
type may admit further inequalities. -/
theorem le_iff (x y : Amount) :
    x.le y = true ↔ ∀ root, x.eval root ≤ y.eval root := by
  refine ⟨le_sound, fun h => ?_⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    have zero (a : Amount) : a.eval (.atom 0) = a.floor := by
      have := height_le (.atom 0) a.refs 0 fun p k _ => by simp [zero_get]
      unfold eval
      omega
    simpa only [zero] using h (.atom 0)
  · apply List.all_eq_true.mpr
    rintro ⟨p,k⟩ here
    apply List.any_eq_true.mpr
    apply Classical.byContradiction
    intro miss
    let n := k + y.floor + 1
    let root := witness n p
    have small : height root y.refs ≤ x.floor := by
      apply height_le
      intro q d mem
      simp only [root, witness_get]
      split
      · rename_i eq
        have bad : ¬ (d + x.floor ≤ k + y.floor) :=
          fun ok => miss ⟨(q,d),mem,decide_eq_true ⟨eq,ok⟩⟩
        unfold n
        omega
      · omega
    have large := height_ge root _ _ here
    have value : root.get p = k + y.floor + 1 := by simp [root, witness_get, n]
    specialize h root
    unfold eval at h
    omega

@[simp] theorem le_refl (x : Amount) : x.le x = true :=
  (le_iff x x).mpr fun _ => Nat.le_refl _

end Amount
end V.Fact
