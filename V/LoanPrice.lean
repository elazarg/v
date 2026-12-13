import V.TimeBase
import V.Syntax

namespace V.Linear

/- Keep three coefficients and their proof together. Defer the degree error
   until the root since a zero factor can cancel an entire subtree. -/
private inductive Price (c : Cost) where
  | poly (base slope square : Nat) (sound : ∀ n, c.eval n ≤ base + slope * n + square * n * n)
  | overflow

private def Price.mul {a b : Cost} (x : Price a) (y : Price b) : Price (.mul a b) :=
  match x, y with
  | .poly 0 0 0 h, _ => .poly 0 0 0 fun n => by
    have hz : a.eval n = 0 := by simpa using h n
    simp [Cost.eval, hz]
  | _, .poly 0 0 0 h => .poly 0 0 0 fun n => by
    have hz : b.eval n = 0 := by simpa using h n
    simp [Cost.eval, hz]
  | .poly k 0 0 h, .poly u v w g => .poly (k * u) (k * v) (k * w) fun n => by
    simpa [Cost.eval, Nat.mul_add, Nat.mul_assoc] using Nat.mul_le_mul (h n) (g n)
  | .poly u v w g, .poly k 0 0 h => .poly (k * u) (k * v) (k * w) fun n => by
    rw [Cost.eval, Nat.mul_comm]
    simpa [Nat.mul_add, Nat.mul_assoc] using Nat.mul_le_mul (h n) (g n)
  | .poly u v 0 h, .poly w z 0 g =>
    .poly (u * w) (u * z + v * w) (v * z) fun n => by
      simpa [Cost.eval, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using Nat.mul_le_mul (h n) (g n)
  | _, _ => .overflow

private def price : (c : Cost) → Price c
  | .lit k => .poly k 0 0 fun n => by simp [Cost.eval]
  | .param => .poly 0 1 0 fun n => by simp [Cost.eval]
  | .bits k => .poly (k + 1) 1 0 fun n => by
    simp [Cost.eval]
    have := Nat.log2_le_self (n + k)
    omega
  | .add a b =>
    match price a, price b with
    | .poly u v w h, .poly x y z g => .poly (u + x) (v + y) (w + z) fun n => by
      simpa [Cost.eval, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using Nat.add_le_add (h n) (g n)
    | _, _ => .overflow
  | .mul a b => (price a).mul (price b)

/-- Print the original expression without polynomial expansion on failure. -/
private def expression : Cost → String
  | .lit k => toString k
  | .param => "n"
  | .bits 0 => "bits(n)"
  | .bits k => s!"bits(n + {k})"
  | .add a b => s!"({expression a} + {expression b})"
  | .mul a b => s!"{expression a}*{expression b}"

/-- Translate a borrowed routine's cost to a bound on incoming capacity.
    Bound each bit length by its argument plus one, then retain the exact
    coefficients of the resulting polynomial through degree two. -/
def loanPrice (k : Nat) (c : Cost) :
    Except String {p : Time k // ∀ n xs, c.eval n ≤ p.eval n xs} :=
  match price c with
  | .poly u v w h => .ok ⟨Time.poly u v w, fun n xs => by simpa using h n⟩
  | .overflow => .error s!"borrowed cost {expression c} exceeds degree two"

end V.Linear
