import V.BoundSearch

namespace V.Borrow.Stream

/-- Sum the per-visit bounds at successive possible destination lengths.
    A fixed helper always sees the entry length. -/
@[simp] def visits (visit : Cost) (growing : Bool) (d : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => visit.eval d + visits visit growing (d + growing.toNat) m

private def triangle (m : Nat) : Nat := m * (m - 1) / 2

private theorem triangle_succ (m : Nat) : triangle (m + 1) = m + triangle m := by
  cases m with
  | zero => decide
  | succ k =>
    change (k + 1 + 1) * (k + 1) / 2 = (k + 1) + (k + 1) * k / 2
    rw [show (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k by
      rw [show k + 1 + 1 = 2 + k by omega, Nat.add_mul, Nat.mul_comm k]]
    exact Nat.mul_add_div (by decide) _ _

private theorem visits_fixed (visit : Cost) (d m : Nat) :
    visits visit false d m = m * visit.eval d := by
  induction m with
  | zero => simp
  | succ m ih => simpa [Nat.succ_mul, Nat.add_comm] using congrArg (visit.eval d + ·) ih

private theorem visits_param (d m : Nat) :
    visits .param true d m = m * d + triangle m := by
  induction m generalizing d with
  | zero => simp [triangle]
  | succ m ih =>
    simp only [visits, Bool.toNat_true, ih, Cost.eval, triangle_succ, Nat.succ_mul, Nat.mul_succ]
    omega

/-- Total bit lengths of [0,n). There is one bit per entry (including zero)
    and n - 2^r extra bits at each threshold 2^r ≤ n for r ≥ 1. -/
private def bitPrefix (n : Nat) : Nat :=
  let b := n.log2 + 1
  n * b + 2 - 2 ^ b

private theorem bitPrefix_succ (n : Nat) :
    bitPrefix (n + 1) = bitPrefix n + (n.log2 + 1) := by
  have bound : 2 ^ (n.log2 + 1) ≤ n * (n.log2 + 1) + 2 := by
    by_cases hz : n.log2 = 0
    · simp [hz]
    have lower := Nat.log2_self_le (n := n) (by intro h; simp [h] at hz)
    have := Nat.mul_le_mul_left n (show 2 ≤ n.log2 + 1 by omega)
    rw [Nat.pow_succ]
    omega
  unfold bitPrefix
  dsimp only
  have upper := Nat.lt_log2_self (n := n)
  by_cases h : n + 1 = 2 ^ (n.log2 + 1)
  · have next : (n + 1).log2 = n.log2 + 1 := by rw [h, Nat.log2_two_pow]
    rw [next, Nat.pow_succ 2 (n.log2 + 1), ← h, Nat.mul_succ, Nat.succ_mul]
    omega
  · have same : (n + 1).log2 = n.log2 := by
      apply (Nat.log2_eq_iff (by omega)).mpr
      refine ⟨?_, by omega⟩
      by_cases hn : n = 0
      · simp [hn]
      exact Nat.le_succ_of_le (Nat.log2_self_le hn)
    rw [same, Nat.succ_mul]
    omega

private theorem visits_bits (k d m : Nat) :
    visits (.bits k) true d m = bitPrefix (d + k + m) - bitPrefix (d + k) := by
  suffices bitPrefix (d + k + m) = bitPrefix (d + k) + visits (.bits k) true d m by omega
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [show d + k + (m + 1) = d + 1 + k + m by omega, ih,
      show d + 1 + k = d + k + 1 by omega, bitPrefix_succ]
    simp [visits, Cost.eval, Nat.add_assoc]

private theorem visits_add (l r : Cost) (d m : Nat) :
    visits (.add l r) true d m = visits l true d m + visits r true d m := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    simp only [visits, Cost.eval, ih]
    ac_rfl

private theorem visits_scale {l : Cost} {k : Nat} (h : ∀ n, l.eval n = k) (r : Cost) (d m : Nat) :
    visits (.mul l r) true d m = k * visits r true d m := by
  induction m generalizing d with
  | zero => simp
  | succ m ih => simp [Cost.eval, h, ih, Nat.mul_add]

private theorem visits_mul_comm (l r : Cost) (d m : Nat) :
    visits (.mul l r) true d m = visits (.mul r l) true d m := by
  induction m generalizing d with
  | zero => simp
  | succ m ih => simp [Cost.eval, ih, Nat.mul_comm]

/-- Sum the squares on [d,d+m). Keep the subtraction outside the
    numerator's positive terms so the identity holds over naturals. -/
private def squares (d m : Nat) :=
  let e := d + m
  (2*e*e*e + e + 3*d*d - (3*e*e + 2*d*d*d + d)) / 6

private theorem visits_square (d m : Nat) :
    visits (.mul .param .param) true d m = squares d m := by
  have scaled : 6 * visits (.mul .param .param) true d m +
      (3*(d+m)*(d+m) + 2*d*d*d + d) =
      2*(d+m)*(d+m)*(d+m) + (d+m) + 3*d*d := by
    induction m generalizing d with
    | zero => simp only [visits]; grind
    | succ m ih =>
      rw [visits, Cost.eval, Cost.eval]
      simp only [Bool.toNat_true]
      have := ih (d+1)
      grind
  unfold squares
  dsimp only
  omega

private theorem visits_product {l r : Cost} {a b c e : Nat}
    (hl : ∀ n, l.eval n = a*n + b) (hr : ∀ n, r.eval n = c*n + e) (d m : Nat) :
    visits (.mul l r) true d m =
      a*c*squares d m + (a*e+b*c)*(m*d + triangle m) + m*(b*e) := by
  rw [← visits_square, ← visits_param]
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    simp only [visits, Cost.eval, hl, hr, ih]
    grind

/-- Retain constants as scalars so either side of a product can scale a sum. -/
private inductive Price (cost : Cost) (d m : Nat) where
  | scalar (k : Nat) (fixed : ∀ n, cost.eval n = k)
  | affine (a b : Nat) (linear : ∀ n, cost.eval n = a*n + b)
  | sum (total : Nat) (sound : visits cost true d m = total)

private def Price.result {cost : Cost} {d m : Nat} :
    Price cost d m → {v : Nat // visits cost true d m = v}
  | .scalar k h => ⟨m * k, by
    induction m generalizing d with
    | zero => simp
    | succ m ih => simp [h, ih, Nat.succ_mul, Nat.add_comm]⟩
  | .affine a b h => ⟨a * (m*d + triangle m) + m*b, by
    rw [← visits_param]
    induction m generalizing d with
    | zero => simp
    | succ m ih => simp only [visits, h, Cost.eval, ih]; grind⟩
  | .sum v h => ⟨v, h⟩

private def closedPrice (d m : Nat) : (cost : Cost) → Option (Price cost d m)
  | .lit k => some (.scalar k (fun _ => rfl))
  | .param => some (.affine 1 0 (by simp [Cost.eval]))
  | .bits k => some (.sum (bitPrefix (d + k + m) - bitPrefix (d + k)) (visits_bits k d m))
  | .add l r => do
    let x ← closedPrice d m l
    let y ← closedPrice d m r
    match x, y with
    | .scalar a ha, .scalar b hb =>
      return .scalar (a + b) (by simp [Cost.eval, ha, hb])
    | .affine a b h, .scalar c g =>
      return .affine a (b+c) (by simp [Cost.eval, h, g, Nat.add_assoc])
    | .scalar c g, .affine a b h =>
      return .affine a (c+b) (by simp [Cost.eval, h, g]; grind)
    | .affine a b h, .affine c e g =>
      return .affine (a+c) (b+e) (by simp [Cost.eval, h, g]; grind)
    | _, _ =>
      return .sum (x.result.val + y.result.val) (by
        rw [visits_add]; exact congr (congrArg Nat.add x.result.property) y.result.property)
  | .mul l r => do
    let x ← closedPrice d m l
    let y ← closedPrice d m r
    match x, y with
    | .scalar a ha, .scalar b hb =>
      return .scalar (a * b) (by simp [Cost.eval, ha, hb])
    | .scalar 0 ha, _ => return .scalar 0 (by simp [Cost.eval, ha])
    | _, .scalar 0 hb => return .scalar 0 (by simp [Cost.eval, hb])
    | .scalar a ha, .sum b hb =>
      return .sum (a * b) (by rw [visits_scale ha, hb])
    | .sum a ha, .scalar b hb =>
      return .sum (b * a) (by rw [visits_mul_comm, visits_scale hb, ha])
    | .scalar c g, .affine a b h =>
      return .affine (c*a) (c*b) (by simp [Cost.eval, h, g]; grind)
    | .affine a b h, .scalar c g =>
      return .affine (a*c) (b*c) (by simp [Cost.eval, h, g]; grind)
    | .affine a b h, .affine c e g =>
      return .sum _ (visits_product h g d m)
    | _, _ => none

private def accumulate (visit : Cost) (d acc : Nat) : Nat → Nat
  | 0 => acc
  | m+1 => accumulate visit (d + 1) (acc + visit.eval d) m

private theorem accumulate_eq (visit : Cost) (d acc m : Nat) :
    accumulate visit d acc m = acc + visits visit true d m := by
  induction m generalizing d acc with
  | zero => simp [accumulate]
  | succ m ih => simp [accumulate, ih, Nat.add_assoc]

/-- Use closed forms for fixed lengths and linear combinations of affine
    products and shifted bit lengths. Other costs
    are evaluated at each successive length with a tail-recursive sum. -/
def fastVisits (visit : Cost) (growing : Bool) (d m : Nat) : Nat :=
  if growing then
    match closedPrice d m visit with
    | some price => price.result.val
    | none => accumulate visit d 0 m
  else
    m * visit.eval d

@[csimp] theorem visits_eq_fastVisits : visits = fastVisits := by
  funext visit growing d m
  cases growing with
  | false => exact visits_fixed visit d m
  | true =>
    unfold fastVisits
    simp only [↓reduceIte]
    split
    · exact (Price.result ‹_›).property
    · rw [accumulate_eq, Nat.zero_add]

end V.Borrow.Stream
