import V.Loan.Bound

/-!
# Checking symbolic loan prices

Expand nonnegative polynomials in two variables, the remaining length after
a cut and the bit length of the original input. The latter is kept symbolic
throughout. A join has a coefficientwise upper envelope. A successful
comparison covers both the omitted prefix and the infinite tail.
-/

namespace V.Loan
namespace Compare

abbrev Key := Nat × Nat
abbrev Poly := List (Key × Nat)

def weight (n d : Nat) (k : Key) := n ^ k.1 * d ^ k.2

def eval (n d : Nat) : Poly → Nat
  | [] => 0
  | (k, c) :: more => weight n d k * c + eval n d more

/-- Remove one matching coefficient. Soundness does not depend on a
uniqueness invariant for keys. -/
def take (k : Key) : Poly → Nat × Poly
  | [] => (0, [])
  | (j,c) :: xs =>
    if k = j then (c, xs) else
    let r := take k xs
    (r.1, (j,c) :: r.2)

theorem eval_take (n d : Nat) (k : Key) (xs : Poly) :
    eval n d xs = weight n d k * (take k xs).1 + eval n d (take k xs).2 := by
  induction xs with
  | nil => simp [eval, take]
  | cons p xs ih =>
    obtain ⟨j,c⟩ := p
    by_cases h : k = j
    · simp [take, h, eval]
    · simp only [take, h, ite_false, eval]
      omega

def merge (op : Nat → Nat → Nat) : Poly → Poly → Poly
  | [], ys => ys
  | (k,c)::xs, ys =>
    let r := take k ys
    (k, op c r.1) :: merge op xs r.2

theorem eval_add (n d : Nat) (xs ys : Poly) :
    eval n d (merge (·+·) xs ys) = eval n d xs + eval n d ys := by
  induction xs generalizing ys with
  | nil => simp [eval, merge]
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp only [merge, eval, ih, Nat.mul_add]
    have := eval_take n d k ys
    omega

theorem eval_max (n d : Nat) (xs ys : Poly) :
    max (eval n d xs) (eval n d ys) ≤ eval n d (merge max xs ys) := by
  induction xs generalizing ys with
  | nil => simp [eval, merge]
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    have h := Nat.max_le.mp (ih (take k ys).2)
    simp only [merge, eval]
    apply Nat.max_le.mpr
    constructor
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left ..)) h.1
    · rw [eval_take n d k ys]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_right ..)) h.2

def scale (k : Key) (c : Nat) (ys : Poly) : Poly :=
  ys.map fun (j,b) => ((k.1 + j.1, k.2 + j.2), c*b)

theorem eval_scale (n d : Nat) (k : Key) (c : Nat) (ys : Poly) :
    eval n d (scale k c ys) = weight n d k * c * eval n d ys := by
  induction ys with
  | nil => simp [eval, scale]
  | cons p ys ih =>
    obtain ⟨j,b⟩ := p
    simp only [scale, List.map_cons, eval, Nat.mul_add] at *
    rw [ih]
    simp only [weight, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

def times : Poly → Poly → Poly
  | [], _ => []
  | (k,c)::xs, ys => merge (·+·) (scale k c ys) (times xs ys)

theorem eval_times (n d : Nat) (xs ys : Poly) :
    eval n d (times xs ys) = eval n d xs * eval n d ys := by
  induction xs with
  | nil => simp [eval, times]
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp only [times, eval_add, eval_scale, eval, ih, Nat.add_mul]

def le : Poly → Poly → Bool
  | [], _ => true
  | (k,c)::xs, ys =>
    let r := take k ys
    decide (c ≤ r.1) && le xs r.2

theorem le_sound {xs ys : Poly} (ok : le xs ys = true) (n d : Nat) :
    eval n d xs ≤ eval n d ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp only [le, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [eval_take n d k ys]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ok.1) (ih ok.2)

/-- A lower estimate only needs one arm of a join. Parsed annotations
use sums and products, so their lower estimate is exact. -/
def poly (cut : Nat) (upper : Bool) : Bound → Poly
  | .lit c => [((0,0),c)]
  | .size => [((1,0),1), ((0,0),cut)]
  | .depth => [((0,1),1)]
  | .add a b => merge (·+·) (poly cut upper a) (poly cut upper b)
  | .mul a b => times (poly cut upper a) (poly cut upper b)
  | .join a b =>
    if upper then merge max (poly cut true a) (poly cut true b) else poly cut false a

theorem bounds (p : Bound) (n cut : Nat) :
    eval n (bits (n+cut)) (poly cut false p) ≤ p.eval (n+cut) ∧
    p.eval (n+cut) ≤ eval n (bits (n+cut)) (poly cut true p) := by
  induction p with
  | lit | size | depth => simp [poly, Bound.eval, eval, weight]
  | add a b h k =>
    simp only [poly, Bound.eval, eval_add]
    exact ⟨Nat.add_le_add h.1 k.1, Nat.add_le_add h.2 k.2⟩
  | mul a b h k =>
    simp only [poly, Bound.eval, eval_times]
    exact ⟨Nat.mul_le_mul h.1 k.1, Nat.mul_le_mul h.2 k.2⟩
  | join a b h k =>
    simp only [poly, Bound.eval, Bool.false_eq_true, ite_false, ite_true]
    refine ⟨Nat.le_trans h.1 (Nat.le_max_left ..), Nat.le_trans ?_ (eval_max ..)⟩
    exact Nat.max_le.mpr ⟨Nat.le_trans h.2 (Nat.le_max_left ..), Nat.le_trans k.2 (Nat.le_max_right ..)⟩

/- The unbounded expansion above is a specification. The executable
checker threads fuel through both sides and refuses before starting an
expensive convolution. For two lists of lengths m and n there are m*n
products. In the worst case each searches through all earlier products. -/
def workLimit : Nat := 131072

private abbrev Expand := Nat → Option (Poly × Nat)

private def combine (op : Poly → Poly → Poly) (multiply : Bool) (x y : Expand) : Expand :=
  fun fuel => do
    let (a, f) ← x fuel
    let (b, g) ← y f
    let pairs := a.length * b.length
    let need := if multiply then pairs * (pairs+1) else a.length+b.length+pairs
    if need > g then none else some (op a b, g-need)

private def expand (cut : Nat) (upper : Bool) : Bound → Expand
  | .lit c => fun f => some ([((0,0),c)], f)
  | .size => fun f => some ([((1,0),1), ((0,0),cut)], f)
  | .depth => fun f => some ([((0,1),1)], f)
  | .add a b => combine (merge (·+·)) false (expand cut upper a) (expand cut upper b)
  | .mul a b => combine times true (expand cut upper a) (expand cut upper b)
  | .join a b =>
    if upper then combine (merge max) false (expand cut true a) (expand cut true b)
    else expand cut false a

private def Exact (proposal : Expand) (p : Poly) : Prop :=
  ∀ fuel r, proposal fuel = some r → r.1 = p

private theorem combine_exact {x y : Expand} {a b : Poly} (op : Poly → Poly → Poly)
    (m : Bool) (hx : Exact x a) (hy : Exact y b) :
    Exact (combine op m x y) (op a b) := by
  intro fuel r ok
  cases ex : x fuel with
  | none => simp [combine, ex] at ok
  | some first =>
    cases ey : y first.2 with
    | none => simp [combine, ex, ey] at ok
    | some second =>
      simp [combine, ex, ey] at ok
      rw [← ok.2, ← hx _ _ ex, ← hy _ _ ey]

private theorem expand_exact (cut : Nat) (b : Bound) (upper : Bool) :
    Exact (expand cut upper b) (poly cut upper b) := by
  induction b generalizing upper with
  | lit | size | depth => intro f r ok; cases ok; rfl
  | add _ _ l r => exact combine_exact _ _ (l _) (r _)
  | mul _ _ l r => exact combine_exact _ _ (l _) (r _)
  | join _ _ l r =>
    cases upper
    · exact l false
    · exact combine_exact _ _ (l true) (r true)

/-- All source ceilings (including procedure budgets) pass through this
check, even if comparing the formula with itself needs no expansion. -/
def affordable (b : Bound) : Bool := (expand 0 true b workLimit).isSome

private def boundedLe (a b : Bound) (cut : Nat) : Bool :=
  match expand cut true a workLimit with
  | none => false
  | some (x,f) =>
    match expand cut false b f with
    | none => false
    | some (y,g) => decide (x.length * y.length ≤ g) && le x y

private theorem boundedLe_sound {a b : Bound} {cut : Nat} (ok : boundedLe a b cut = true) :
    le (poly cut true a) (poly cut false b) = true := by
  unfold boundedLe at ok
  split at ok
  · contradiction
  · rename_i x f ex
    split at ok
    · contradiction
    · rename_i y g ey
      rw [← expand_exact cut a true _ _ ex, ← expand_exact cut b false _ _ ey]
      simp only [Bool.and_eq_true] at ok
      exact ok.2

/-- Canonicalize maxima before choosing a lower arm for the fallback
comparison. Keep the result independent of the order of source branches. -/
private def ordered : Bound → Bound
  | .join a b =>
    let x := ordered a
    let y := ordered b
    if compare x y == .lt then .join y x else .join x y
  | .mul a b => .mul (ordered a) (ordered b)
  | .add a b => .add (ordered a) (ordered b)
  | x => x

private theorem ordered_eval (x : Bound) (n : Nat) : (ordered x).eval n = x.eval n := by
  induction x with
  | join a b ha hb =>
    simp only [ordered]
    split <;> simp [Bound.eval, ha, hb, Nat.max_comm]
  | _ => simp_all [ordered, Bound.eval]

def verify (a b : Bound) (cut : Nat) : Bool :=
  decide (cut ≤ 8) &&
    (List.range cut).all (fun n => decide (a.eval n ≤ b.eval n)) &&
    boundedLe a (ordered b) cut

theorem verify_sound {a b : Bound} {cut : Nat} (ok : verify a b cut = true) (n : Nat) :
    a.eval n ≤ b.eval n := by
  simp only [verify, Bool.and_eq_true] at ok
  obtain ⟨⟨_, small⟩, large⟩ := ok
  by_cases h : n < cut
  · exact of_decide_eq_true (List.all_eq_true.mp small n (List.mem_range.mpr h))
  · have tail := Nat.le_trans (bounds a (n-cut) cut).2
      (Nat.le_trans (le_sound (boundedLe_sound large) _ _) (bounds (ordered b) (n-cut) cut).1)
    simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt h), ordered_eval] using tail

/-- Compare corresponding arms in either order before expanding a maximum. -/
def aligned : Bound → Bound → Bool
  | .lit a, .lit b => decide (a ≤ b)
  | .size, .size | .depth, .depth => true
  | .add a b, .add c d | .mul a b, .mul c d => aligned a c && aligned b d
  | .join a b, .join c d =>
    (aligned a c && aligned b d) || (aligned a d && aligned b c)
  | _, _ => false

@[simp] theorem aligned_refl (x : Bound) : aligned x x = true := by
  induction x <;> simp_all [aligned]

theorem aligned_sound {x y : Bound} (h : aligned x y = true) (n : Nat) :
    x.eval n ≤ y.eval n := by
  induction x generalizing y <;> cases y <;>
    simp only [aligned, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    <;> try contradiction
  case lit.lit => exact h
  case size.size | depth.depth => exact Nat.le_refl _
  case add.add a b p q c d => exact Nat.add_le_add (p h.1) (q h.2)
  case mul.mul a b p q c d => exact Nat.mul_le_mul (p h.1) (q h.2)
  case join.join a b p q c d =>
    rcases h with h | h
    · exact Nat.max_le.mpr ⟨Nat.le_trans (p h.1) (Nat.le_max_left ..),
        Nat.le_trans (q h.2) (Nat.le_max_right ..)⟩
    · exact Nat.max_le.mpr ⟨Nat.le_trans (p h.1) (Nat.le_max_right ..),
        Nat.le_trans (q h.2) (Nat.le_max_left ..)⟩

end Compare

def Bound.fits (a b : Bound) : Bool :=
  Compare.aligned a b || [0,1,2,4,8].any (Compare.verify a b)

theorem Bound.fits_sound {a b : Bound} (h : a.fits b = true) (n : Nat) :
    a.eval n ≤ b.eval n := by
  simp only [fits, Bool.or_eq_true] at h
  rcases h with same | checked
  · exact Compare.aligned_sound same n
  · obtain ⟨_, _, ok⟩ := List.any_eq_true.mp checked
    exact Compare.verify_sound ok n

/-- A published bound carries evidence of coverage at every length. -/
structure Quote (actual : Bound) where
  bill : Bound
  valid : ∀ n, actual.eval n ≤ bill.eval n
  deriving Repr

def Quote.exact (a : Bound) : Quote a := ⟨a, fun _ => Nat.le_refl _⟩

def Quote.publish {a : Bound} (q : Quote a) (b : Bound) (h : q.bill.fits b = true) : Quote a :=
  ⟨b, fun n => Nat.le_trans (q.valid n) (Bound.fits_sound h n)⟩

end V.Loan
