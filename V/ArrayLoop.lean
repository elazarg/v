import V.Scan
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

/-- A condition includes the control transfer. Immediate comparisons
    read a named slot directly. Other tests first evaluate a formula. -/
structure Condition (α : Type) where
  cost : Nat
  run : α → Timed Bool cost

def Condition.eqLit (read : α → Word) (value : Word) : Condition α :=
  ⟨1, fun args => .full (read args == value) 1⟩

/-- Reserve the expression's full allowance and one exit step. The selected
    return evaluates its expression once and reports its actual work. -/
structure Exit (α : Type) (r : Bool) where
  cost : Nat
  run : α → Timed (Result r) cost

def Exit.bare : Exit α false := ⟨1, fun _ => ⟨.done, 1, Nat.le_refl _⟩⟩

def Exit.word {cost : Nat} (read : α → Timed Word cost) : Exit α true :=
  ⟨1 + cost, fun env =>
    let out := read env
    ⟨.word out.val, 1 + out.spent, Nat.add_le_add_left out.paid _⟩⟩

/-- Returning a literal or a slot pays one read and one exit. -/
def Exit.immediate (read : α → Word) : Exit α true :=
  .word (fun env => .full (read env) 1)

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
  run d :=
    let out := ret.run d
    ⟨d, some out.val, out.spent⟩
  safe d := (ret.run d).paid

/-- A condition reads the incoming frame exactly once. An arm includes
    the shared continuation if and only if it reaches that continuation. -/
def branch (test : Condition (Digit k)) (yes no : Body k r) : Body k r where
  limit := test.cost + max yes.limit no.limit
  stops := yes.stops && no.stops
  run d :=
    let decision := test.run d
    let out := if decision.val then yes.run d else no.run d
    { out with work := decision.spent + out.work }
  safe d := by
    have paid := (test.run d).paid
    have := yes.safe d
    have := no.safe d
    dsimp only
    split <;> omega
  returns h d := by
    obtain ⟨left, right⟩ := Bool.and_eq_true _ _ |>.mp h
    dsimp only
    split
    · exact yes.returns left d
    · exact no.returns right d

def mac (m a : Fin k) (rest : Body k r) : Body k r where
  stops := rest.stops
  returns h d := rest.returns h _
  limit := 1 + rest.limit
  run d :=
    let (lo, hi) := Word.mac d.word d.args[m] d.args[a]
    let out := rest.run ⟨lo, d.args.set a.val hi a.isLt⟩
    { out with work := 1 + out.work }
  safe _ := Nat.add_le_add_left (rest.safe _) _

def assignTimed (update : Digit k → Timed (Digit k) cost) (rest : Body k r) : Body k r where
  stops := rest.stops
  returns h d := rest.returns h (update d).val
  limit := cost + rest.limit
  run d :=
    let step := update d
    let out := rest.run step.val
    { out with work := step.spent + out.work }
  safe d := Nat.add_le_add (update d).paid (rest.safe (update d).val)

def assign (cost : Nat) (update : Digit k → Digit k) (rest : Body k r) : Body k r :=
  assignTimed (fun d => .full (update d) cost) rest

structure Pass (k n : Nat) (r : Bool) where
  data : Vector Word n
  args : Vector Word k
  returned : Option (Result r) := none
  work : Nat := 1

def visit (b : Body k r) (p : Pass k n r) (i : Fin n) : Pass k n r :=
  let out := b.run ⟨p.data[i], p.args⟩
  ⟨p.data.set i.val out.word i.isLt, out.args, out.returned, p.work + 1 + out.work⟩

private abbrev go (reverse : Bool) (b : Body k r) :=
  Scan.walk (n := n) reverse (fun p : Pass k n r => p.returned.isSome) (visit b)

private theorem go_safe (reverse : Bool) (b : Body k r) (p : Pass k n r)
    (offset left : Nat) (h : offset + left ≤ n) :
    (go reverse b p offset left h).work ≤ p.work + left * (1 + b.limit) := by
  induction left generalizing p offset with
  | zero => simp [go, Scan.walk]
  | succ left ih =>
    rw [go, Scan.walk, Nat.succ_mul]
    split
    · omega
    · apply Nat.le_trans (ih _ _ _)
      let i := Scan.cursor reverse n offset (by omega)
      have := b.safe ⟨p.data[i], p.args⟩
      change p.work + 1 + (b.run ⟨p.data[i], p.args⟩).work + _ ≤ _
      omega

private def scanCount (b : Body k r) (data : Vector Word n) (args : Vector Word k)
    (reverse : Bool) (count : Nat) (h : count ≤ n) :
    {p : Pass k n r // p.work ≤ 1 + count * (1 + b.limit)} :=
  let p : Pass k n r := { data, args }
  ⟨go reverse b p 0 count (by omega), go_safe reverse b p 0 count _⟩

def scan (b : Body k r) (data : Vector Word n) (args : Vector Word k) (reverse : Bool) :
    {p : Pass k n r // p.work ≤ 1 + n * (1 + b.limit)} :=
  b.scanCount data args reverse n (Nat.le_refl _)

/-- A different proof of early termination changes only the loop bound. -/
theorem scan_congr {a b : Body k r} (same : a.run = b.run)
    (data : Vector Word n) (args : Vector Word k) (reverse : Bool) :
    (a.scan data args reverse).val = (b.scan data args reverse).val := by
  have h : visit (n := n) a = visit b := by
    funext p i
    simp only [visit, same]
  simp only [scan, scanCount, go, h]

/-- The caller evaluates and pays for the limit once before entry.
    Updates to the arguments during the pass cannot change the count. -/
def scanUpTo (b : Body k r) (data : Vector Word n) (args : Vector Word k)
    (reverse : Bool) (limit : Nat) :
    {p : Pass k n r // p.work ≤ 1 + min n limit * (1 + b.limit)} :=
  b.scanCount data args reverse (min n limit) (Nat.min_le_left _ _)

/-- Transport a per-element simulation through a scan with a frozen limit.
    The relation chooses which of the values, effects and costs must agree. -/
theorem scanUpTo_simulation (b : Body k r) (data : Vector Word n) (args : Vector Word k)
    (reverse : Bool) (limit : Nat) (halt : σ → Bool) (step : σ → Fin n → σ)
    (rel : Pass k n r → σ → Prop)
    (exits : ∀ p x, rel p x → p.returned.isSome = halt x)
    (advance : ∀ p x, rel p x → p.returned.isSome = false → ∀ i, rel (b.visit p i) (step x i))
    {x} (start : rel {data, args} x) :
    rel (b.scanUpTo data args reverse limit).val (Scan.run reverse halt step x limit) :=
  Scan.simulation reverse (stop := fun p : Pass k n r => p.returned.isSome)
    (step := b.visit) (halt := halt) (visit := step)
    rel exits advance start limit

theorem scanUpTo_eq_scan (b : Body k r) (data : Vector Word n) (args : Vector Word k)
    (reverse : Bool) (limit : Nat) (h : n ≤ limit) :
    (b.scanUpTo data args reverse limit).val = (b.scan data args reverse).val := by
  simp only [scanUpTo, scan, scanCount]
  congr 1
  exact Nat.min_eq_left h

theorem scanUpTo_zero (b : Body k r) (data : Vector Word n) (args : Vector Word k)
    (reverse : Bool) : (b.scanUpTo data args reverse 0).val = { data, args } := by
  simp [scanUpTo, scanCount, go, Scan.walk]

private theorem go_unchanged (reverse : Bool) (b : Body k r) (p : Pass k n r)
    (offset left : Nat) (h : offset + left ≤ n) (i : Nat) (hi : i < n)
    (outside : if reverse then i + (offset + left) < n else offset + left ≤ i) :
    (go reverse b p offset left h).data[i] = p.data[i] := by
  induction left generalizing p offset with
  | zero => rfl
  | succ left ih =>
    rw [go, Scan.walk]
    split
    · rfl
    · rw [ih _ _ _ (by rwa [Nat.add_right_comm offset 1, Nat.add_assoc])]
      refine Vector.getElem_set_ne (Fin.isLt _) hi ?_
      cases reverse <;> simp [Scan.cursor] at outside ⊢ <;> omega

/-- A forward pass leaves the rest of the array untouched. A reverse
    pass has the same guarantee measured from the other end. -/
theorem scanUpTo_unchanged (b : Body k r) (data : Vector Word n) (args : Vector Word k)
    (reverse : Bool) (limit i : Nat) (hi : i < n)
    (outside : if reverse then i + limit < n else limit ≤ i) :
    (b.scanUpTo data args reverse limit).val.data[i] = data[i] := by
  apply go_unchanged
  cases reverse <;> simp at outside ⊢ <;> omega

private theorem go_returned (reverse : Bool) (b : Body k r) (p : Pass k n r)
    (offset left : Nat) (h : offset + left ≤ n)
    (done : p.returned.isSome = true) : go reverse b p offset left h = p := by
  cases left <;> simp [go, Scan.walk, done]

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
      let i := Scan.cursor reverse (n+1) 0 (by omega)
      let next := visit b start i
      have done : next.returned.isSome = true := b.returns stops _
      have eq : p = next := by
        change go reverse b start 0 (n+1) (by omega) = next
        rw [go, Scan.walk, ite_eq_right (by simp [start])]
        exact go_returned reverse b next 1 n _ done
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
