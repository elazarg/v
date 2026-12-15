import V.IndexProof
import V.Borrow
import V.WordTime

namespace V.Borrow.Indexed

/-- Only the initialized prefix is visible. Neither stores nor swaps can
    invalidate a checked index or change the length of the loan. -/
structure State (k n : Nat) where
  data : Vector Word n
  vars : Vector Word k

/-- Only sequential callees use frames. Their peaks combine by maximum
    across calls, continuations and all iterations of a visit. -/
structure Pass (k n depth : Nat) where
  state : State k n
  work : Nat
  peak : Fin (depth + 1)

def maxPeak {a b : Nat} (x : Fin (a + 1)) (y : Fin (b + 1)) : Fin (max a b + 1) :=
  ⟨max x.val y.val, by have := x.isLt; have := y.isLt; omega⟩

/-- Straight-line instructions share one semantics for a counted cursor
    and the scoped addresses of a data-dependent descent. -/
structure Action (k : Nat) (scope : Nat → Type) where
  cost : Nat
  run : {n : Nat} → scope n → State k n → Timed (State k n) cost

namespace Action

variable {k cost : Nat} {scope : Nat → Type}

def skip : Action k scope := ⟨0, fun _ s => .full s 0⟩

def seq (a b : Action k scope) : Action k scope :=
  ⟨a.cost + b.cost, fun i s => (a.run i s).bind (b.run i)⟩

def load (a : Location scope) (dest : Fin k) : Action k scope :=
  ⟨a.cost + 1, fun i s =>
    .full { s with vars := s.vars.set dest.val s.data[a.read i] dest.isLt } _⟩

def store (a : Location scope) (value : Vector Word k → Timed Word cost) : Action k scope :=
  ⟨a.cost + cost + 1, fun i s =>
    ((Timed.full (a.read i) a.cost).bind fun j =>
      (value s.vars).map fun w => { s with data := s.data.set j.val w j.isLt }).add 1⟩

def swap (a b : Location scope) : Action k scope :=
  ⟨a.cost + b.cost + 4, fun i s =>
    let j := a.read i
    let l := b.read i
    .full { s with data := s.data.swap j.val l.val j.isLt l.isLt } _⟩

def assign (dest : Fin k) (value : Vector Word k → Timed Word cost) : Action k scope :=
  ⟨cost + 1, fun _ s =>
    ((value s.vars).map fun w => { s with vars := s.vars.set dest.val w dest.isLt }).add 1⟩

end Action

abbrev Block (k d : Nat) := Action k (fun n => Fin (n / d))

namespace Block

variable {k d n : Nat}

/-- Count down the unvisited suffix while exposing an increasing cursor.
    Each iteration pays for the successful test and the advance. -/
def go (body : Block k d) (s : State k n) (work : Nat) :
    (left : Nat) → left ≤ n / d → State k n × Nat
  | 0, _ => (s, work + 1)
  | left + 1, h =>
    let i : Fin (n / d) := ⟨n / d - (left + 1), by omega⟩
    let out := body.run i s
    go body out.val (work + (out.spent + 2)) left (by omega)

private theorem go_work (body : Block k d) (s : State k n) (work left : Nat) (h : left ≤ n / d) :
    (go body s work left h).2 ≤ work + 1 + left * (body.cost + 2) := by
  induction left generalizing s work with
  | zero => simp [go]
  | succ left ih =>
    rw [go, Nat.succ_mul]
    apply Nat.le_trans (ih ..)
    have paid := (body.run ⟨n / d - (left + 1), by omega⟩ s).paid
    omega

/-- One length/quotient setup and one initialization tick. The last
    unsuccessful test is charged even on the empty input. -/
def scan (body : Block k d) (s : State k n) := go body s 2 (n / d) (Nat.le_refl _)

theorem scan_work (body : Block k d) (s : State k n) :
    (body.scan s).2 ≤ 3 + n / d * (body.cost + 2) :=
  go_work ..

/-- Round the per-word coefficient up once so that the public price
    composes with the existing polynomial cost language. -/
def rate (body : Block k d) := (body.cost + 2 + d - 1) / d

theorem scan_paid (body : Block k d) (pos : 0 < d) (s : State k n) :
    (body.scan s).2 ≤ 3 + n * body.rate := by
  apply Nat.le_trans (scan_work body s)
  have large : body.cost + 2 ≤ d * body.rate := by
    unfold rate
    have := Nat.div_add_mod (body.cost + 2 + d - 1) d
    have := Nat.mod_lt (body.cost + 2 + d - 1) pos
    omega
  have bound := Nat.mul_le_mul_left (n / d) large
  rw [← Nat.mul_assoc] at bound
  exact Nat.add_le_add_left (Nat.le_trans bound
    (Nat.mul_le_mul_right body.rate (Nat.div_mul_le_self n d))) 3

end Block

end V.Borrow.Indexed

namespace V.Borrow

/-- Run one indexed edit, restore the original loan and continue.
    A slot reserved before the edit stays available to its caller. -/
def Tail.withIndexedPass {k : Nat} {room r : Bool} (price : Cost) (depth : Nat)
    (scan : {n : Nat} → Nat → Indexed.State k n → Indexed.Pass k n depth)
    (safe : ∀ {n : Nat} (extra : Nat) (s : Indexed.State k n), (scan extra s).work ≤ price.eval n)
    (rest : Tail k room r) : Tail k room r where
  bound := .add price rest.bound
  depth := max depth rest.depth
  run b args spare :=
    let start : Indexed.State k b.data.size := ⟨b.data.toVector, args⟩
    let pass := scan (b.capacity - b.data.size) start
    let mid : Buffer := ⟨pass.state.data.toArray, b.capacity, by simpa using b.fits⟩
    have len : mid.data.size = b.data.size := pass.state.data.size_toArray
    let out := rest.run mid pass.state.vars (by rw [len]; exact spare)
    have paid : out.work ≤ rest.bound.eval b.data.size := by rw [← len]; exact out.paid
    ⟨out.result, out.after, pass.work + out.work, Nat.add_le_add (safe _ start) paid,
      out.capacity, by rw [← len]; exact out.length, Indexed.maxPeak pass.peak out.peak⟩

/-- Counted cursors and tree walks use no child frames. -/
def Tail.withIndices {k : Nat} {room r : Bool} (price : Cost)
    (scan : {n : Nat} → Indexed.State k n → Indexed.State k n × Nat)
    (safe : ∀ {n : Nat} (s : Indexed.State k n), (scan s).2 ≤ price.eval n)
    (rest : Tail k room r) : Tail k room r :=
  withIndexedPass price 0 (fun _ s =>
    let out := scan s
    ⟨out.1, out.2, 0⟩) (fun _ s => safe s) rest

def Tail.indexed {k d : Nat} {room r : Bool} (body : Indexed.Block k d) (pos : 0 < d)
    (rest : Tail k room r) : Tail k room r :=
  Tail.withIndices (.add (.lit 3) (.mul .param (.lit body.rate))) body.scan
    (body.scan_paid pos) rest

end V.Borrow
