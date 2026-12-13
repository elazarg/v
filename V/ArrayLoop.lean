import V.Buffer
import V.Polynomial
import V.PoolSyntax

namespace V.Borrow

/- An array loan exposes a single mutable element at a time. The vector length
   indexes the loop invariant, so the element cannot escape a resize. -/

structure Digit (k : Nat) where
  word : Word
  args : Vector Word k

/-- A word-returning function cannot produce a bare successful exit. -/
inductive Result : Bool → Type where
  | done : Result false
  | word (value : Word) : Result true

def Result.word? : Result r → Option Word
  | .done => none
  | .word x => some x

/-- Executing a return pays for the optional expression and one exit step. -/
structure Exit (α : Type) (r : Bool) where
  cost : Nat
  read : α → Result r

def Exit.bare : Exit α false := ⟨1, fun _ => .done⟩

structure Step (k : Nat) (r : Bool) extends Digit k where
  returned : Option (Result r)
  work : Nat

structure Body (k : Nat) (r : Bool) where
  limit : Nat
  run : Digit k → Step k r
  safe : ∀ d, (run d).work ≤ limit
  stops : Bool
  returns : stops = true → ∀ d, (run d).returned.isSome = true

variable {k n : Nat} {r : Bool}

namespace Body

def finish : Body k r where
  stops := false
  returns := by simp
  limit := 0
  run d := ⟨d, none, 0⟩
  safe _ := Nat.le_refl _

def exit (ret : Exit (Digit k) r) : Body k r where
  stops := true
  returns _ _ := rfl
  limit := ret.cost
  run d := ⟨d, some (ret.read d), ret.cost⟩
  safe _ := Nat.le_refl _

def guardEq (read : Digit k → Word) (value : Word) (ret : Exit (Digit k) r)
    (rest : Body k r) : Body k r where
  stops := rest.stops
  returns h d := by
    dsimp only
    split
    · rfl
    · exact rest.returns h d
  limit := 1 + max ret.cost rest.limit
  run d :=
    if read d == value then ⟨d, some (ret.read d), 1 + ret.cost⟩
    else
      let out := rest.run d
      { out with work := 1 + out.work }
  safe d := by
    have := rest.safe d
    dsimp only
    split <;> dsimp only <;> omega

def mac (m a : Fin k) (rest : Body k r) : Body k r where
  stops := rest.stops
  returns h d := rest.returns h _
  limit := 1 + rest.limit
  run d :=
    let (lo, hi) := Word.mac d.word d.args[m] d.args[a]
    let out := rest.run ⟨lo, d.args.set a.val hi a.isLt⟩
    { out with work := 1 + out.work }
  safe _ := Nat.add_le_add_left (rest.safe _) _

def assign (cost : Nat) (update : Digit k → Digit k) (rest : Body k r) : Body k r where
  stops := rest.stops
  returns h d := rest.returns h (update d)
  limit := cost + rest.limit
  run d :=
    let out := rest.run (update d)
    { out with work := cost + out.work }
  safe d := Nat.add_le_add_left (rest.safe (update d)) _

structure Pass (k n : Nat) (r : Bool) where
  data : Vector Word n
  args : Vector Word k
  returned : Option (Result r) := none
  work : Nat := 1

private def visit (b : Body k r) (p : Pass k n r) (i : Fin n) : Pass k n r :=
  let out := b.run ⟨p.data[i], p.args⟩
  ⟨p.data.set i.val out.word i.isLt, out.args, out.returned, p.work + 1 + out.work⟩

/-- Both orders count down the same remaining visits. Reverse traversal
    selects the last remaining slot without reversing or copying the data. -/
private def cursor (reverse : Bool) (n left : Nat) (h : left + 1 ≤ n) : Fin n :=
  if reverse then ⟨left, by omega⟩ else ⟨n - (left + 1), by omega⟩

/-- Each step has a proof that the cursor is within the initialized prefix.
    A return halts the entire function, preserving all earlier writes. -/
private def go (reverse : Bool) (b : Body k r) (p : Pass k n r) : (left : Nat) → left ≤ n → Pass k n r
  | 0, _ => p
  | left + 1, h =>
    if p.returned.isSome then p
    else go reverse b (visit b p (cursor reverse n left h)) left (by omega)

private theorem go_safe (reverse : Bool) (b : Body k r) (p : Pass k n r) (left : Nat) (h : left ≤ n) :
    (go reverse b p left h).work ≤ p.work + left * (1 + b.limit) := by
  induction left generalizing p with
  | zero => simp [go]
  | succ left ih =>
    rw [go, Nat.succ_mul]
    split
    · omega
    · apply Nat.le_trans (ih _ _)
      let i := cursor reverse n left h
      have := b.safe ⟨p.data[i], p.args⟩
      change p.work + 1 + (b.run ⟨p.data[i], p.args⟩).work + _ ≤ _
      omega

def scan (b : Body k r) (data : Vector Word n) (args : Vector Word k) (reverse : Bool) :
    {p : Pass k n r // p.work ≤ 1 + n * (1 + b.limit)} :=
  let p : Pass k n r := { data, args }
  ⟨go reverse b p n (Nat.le_refl _), go_safe reverse b p n _⟩

private theorem go_returned (reverse : Bool) (b : Body k r) (p : Pass k n r) (left : Nat) (h : left ≤ n)
    (done : p.returned.isSome = true) : go reverse b p left h = p := by
  cases left <;> simp [go, done]

/-- If every path through the loop body returns, the continuation runs
    only at length zero. The two paths cannot both spend their budgets. -/
def loopBound (b : Body k r) (rest : Cost) : Cost :=
  if b.stops then .lit (1 + max (1 + b.limit) (rest.eval 0))
  else .add (.add (.lit 1) (.mul .param (.lit (1 + b.limit)))) rest

theorem scan_cost (b : Body k r) (data : Vector Word n) (args : Vector Word k) (rest : Cost) (reverse : Bool) :
    let p := (b.scan data args reverse).val
    p.work ≤ (b.loopBound rest).eval n ∧
      (p.returned = none → p.work + rest.eval n ≤ (b.loopBound rest).eval n) := by
  intro p
  unfold loopBound
  split
  · rename_i stops
    cases n with
    | zero =>
      change 1 ≤ 1 + max (1 + b.limit) (rest.eval 0) ∧
        (_ → 1 + rest.eval 0 ≤ 1 + max (1 + b.limit) (rest.eval 0))
      omega
    | succ n =>
      let start : Pass k (n+1) r := { data, args }
      let i := cursor reverse (n+1) n (Nat.le_refl _)
      let next := visit b start i
      have done : next.returned.isSome = true := b.returns stops _
      have eq : p = next := by
        change go reverse b start (n+1) (Nat.le_refl _) = next
        rw [go, ite_eq_right (by simp [start])]
        exact go_returned reverse b next n _ done
      rw [eq]
      constructor
      · have safe := b.safe ⟨data[i], args⟩
        change 1 + 1 + (b.run ⟨data[i], args⟩).work ≤ 1 + max (1 + b.limit) (rest.eval 0)
        omega
      · intro h
        simp [h] at done
  · have hp : p.work ≤ 1 + n * (1 + b.limit) := (b.scan data args reverse).property
    exact ⟨Nat.le_trans hp (Nat.le_add_right _ _), fun _ => Nat.add_le_add_right hp _⟩

end Body

end V.Borrow
