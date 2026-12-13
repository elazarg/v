import V.IndexLoop

namespace V.Borrow.Indexed

/-- A step can stop or choose a checked successor. Its work includes
    the decision to stop or advance. -/
structure Step (dir : Direction) (k n : Nat) (i : Fin n) where
  state : State k n
  next : Option (Successor dir i)
  work : Nat

structure Walk (dir : Direction) (k : Nat) where
  cost : Nat
  run : {n : Nat} → (i : Fin n) → State k n → {out : Step dir k n i // out.work ≤ cost}

abbrev Descent := Walk .down
abbrev Ascent := Walk .up

variable {dir : Direction} {k n : Nat}

namespace Direction

def start (dir : Direction) (h : 0 < n) : Fin n :=
  match dir with
  | .down => ⟨0, h⟩
  | .up => ⟨n - 1, by omega⟩

/-- With `left` visits left, descending would pass the end of the
    array, or ascending would push the one-based index below one. -/
def Remaining : Direction → Fin n → Nat → Prop
  | .down, i, left => n < 2 ^ left * (i.val + 1)
  | .up, i, left => i.val + 1 < 2 ^ left

theorem initial (dir : Direction) (h : 0 < n) :
    dir.Remaining (dir.start h) (n.log2 + 1) := by
  cases dir <;> simpa [Remaining, start, Nat.sub_add_cancel h] using Nat.lt_log2_self (n := n)

theorem live {i : Fin n} (h : dir.Remaining i 0) : False := by
  cases dir <;> simp [Remaining] at h <;> omega

theorem advance {left : Nat} {i : Fin n} (h : dir.Remaining i (left + 1))
    (j : Successor dir i) : dir.Remaining j.val left := by
  have step := j.property
  cases dir with
  | down =>
    simp only [Remaining, Advances, Nat.pow_succ, Nat.mul_assoc] at h step ⊢
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (by omega))
  | up =>
    simp only [Remaining, Advances, Nat.pow_succ] at h step ⊢
    omega

end Direction

namespace Walk

def go (body : Walk dir k) (i : Fin n) (s : State k n) (work : Nat) :
    (left : Nat) → dir.Remaining i left → State k n × Nat
  | 0, h => False.elim (Direction.live h)
  | left + 1, h =>
    let out := (body.run i s).val
    match out.next with
    | none => (out.state, work + out.work)
    | some j => go body j.val out.state (work + out.work) left (Direction.advance h j)

private theorem go_paid (body : Walk dir k) (i : Fin n) (s : State k n) (work left : Nat)
    (h : dir.Remaining i left) :
    (body.go i s work left h).2 ≤ work + body.cost * left := by
  induction left generalizing i s work with
  | zero => exact False.elim (Direction.live h)
  | succ left ih =>
    have paid := (body.run i s).property
    rw [go, Nat.mul_succ]
    split
    · simp only; omega
    · apply Nat.le_trans (ih ..)
      omega

/-- Charge setup and the empty test once, even on empty arrays. -/
def scan (body : Walk dir k) (s : State k n) : State k n × Nat :=
  if h : 0 < n then
    body.go (dir.start h) s 2 (n.log2 + 1) (dir.initial h)
  else (s, 2)

theorem scan_paid (body : Walk dir k) (s : State k n) :
    (body.scan s).2 ≤ 2 + body.cost * (n.log2 + 1) := by
  unfold scan
  split
  · exact go_paid ..
  · exact Nat.le_add_right ..

end Walk
end V.Borrow.Indexed

namespace V.Borrow

private def Tail.walk {dir : Indexed.Direction} {k : Nat} {room r : Bool}
    (body : Indexed.Walk dir k) (rest : Tail k room r) : Tail k room r :=
  Tail.withIndices (.add (.lit 2) (.mul (.lit body.cost) (.bits 0))) body.scan
    body.scan_paid rest

def Tail.descend {k : Nat} {room r : Bool} (body : Indexed.Descent k)
    (rest : Tail k room r) : Tail k room r := Tail.walk body rest

def Tail.ascend {k : Nat} {room r : Bool} (body : Indexed.Ascent k)
    (rest : Tail k room r) : Tail k room r := Tail.walk body rest

end V.Borrow
