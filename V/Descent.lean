import V.IndexLoop
import V.Traversal

namespace V.Borrow.Indexed

/-- A step can stop or choose a checked successor. Its work includes
    the decision to stop or advance. -/
structure Decision (k n : Nat) (Resume : Type) where
  state : State k n
  next : Option Resume
  work : Nat

abbrev Step (dir : Direction) (k n : Nat) (i : Fin n) := Decision k n (Successor dir i)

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

end Direction

namespace Walk

abbrev Cursor (k n : Nat) := Option (Fin n) × State k n

/-- For descent, use the number of whole copies of the one-based index
    that fit in the length. Doubling the index at least halves that number. -/
def width (dir : Direction) : Cursor k n → Nat
  | (none, _) => 0
  | (some i, _) => match dir with
    | .up => i.val + 1
    | .down => n / (i.val + 1)

def step (body : Walk dir k) : Traversal.Step (Cursor k n)
  | (none, _) => none
  | (some i, s) =>
    let out := (body.run i s).val
    some ((out.next.map Subtype.val, out.state), out.work)

theorem halves {i : Fin n} (j : Successor dir i) (s t : State k n) :
    2 * width dir (some j.val, t) ≤ width dir (some i, s) := by
  have edge := j.property
  cases dir with
  | up => exact edge
  | down =>
    change 2 * i.val + 1 ≤ j.val.val at edge
    simp only [width]
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show 2 * (i.val + 1) ≤ j.val.val + 1 by omega))
      (Nat.div_mul_le_self ..)

theorem valid (body : Walk dir k) :
    Traversal.Valid (step (n := n) body) (width dir) body.cost := by
  rintro ⟨_ | i, s⟩
  · rfl
  · refine ⟨?_, ?_, (body.run i s).property⟩
    · cases dir with
      | up => exact Nat.succ_pos _
      | down => exact Nat.div_pos i.isLt (Nat.succ_pos _)
    cases (body.run i s).val.next with
    | none => simp [width]
    | some j => exact halves j _ _

def start (dir : Direction) (s : State k n) : Cursor k n :=
  (if h : 0 < n then some (dir.start h) else none, s)

/-- No live cursor is discarded when the logarithmic fuel runs out. -/
theorem complete (body : Walk dir k) (s : State k n) :
    let out := Traversal.run (step body) (start dir s) 2 (n.log2 + 1)
    out.1.1 = none ∧ out.2 ≤ 2 + body.cost * (n.log2 + 1) := by
  have w : width dir (start dir s) = n := by
    unfold start
    split
    · cases dir <;> simp [width, Direction.start] <;> omega
    · simp [width]; omega
  have ok := valid (n := n) body
  obtain ⟨done, paid⟩ := Traversal.complete ok (start dir s) 2 (n.log2 + 1)
    (by rw [w]; exact Nat.lt_log2_self)
  refine ⟨?_, paid⟩
  have stop := (Traversal.terminal ok _).mp done
  generalize Traversal.run _ _ _ _ = out at stop ⊢
  rcases out with ⟨⟨_ | i, s⟩, work⟩
  · rfl
  · contradiction

/-- Charge setup and the empty test once, even on empty arrays. -/
def scan (body : Walk dir k) (s : State k n) : State k n × Nat :=
  let out := Traversal.run (step body) (start dir s) 2 (n.log2 + 1)
  (out.1.2, out.2)

theorem scan_paid (body : Walk dir k) (s : State k n) :
    (body.scan s).2 ≤ 2 + body.cost * (n.log2 + 1) :=
  (body.complete s).2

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
