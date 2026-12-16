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

/-- A complete group pays for its successful test and advance. -/
def visit (body : Block k d) (p : State k n × Nat) (i : Fin (n / d)) : State k n × Nat :=
  let out := body.run i p.1
  (out.val, p.2 + (out.spent + 2))

/-- Prepay initialization and the terminal test, including on empty inputs. -/
def scan (body : Block k d) (s : State k n) : State k n × Nat :=
  V.Scan.run false (fun _ => false) body.visit (s, 3) (n / d)

theorem scan_fold (body : Block k d) (s : State k n) :
    body.scan s = (List.finRange (n / d)).foldl body.visit (s, 3) :=
  V.Scan.foldl _ _

/-- A value invariant can ignore the running charge, even for helpers
    whose cost depends on the words encountered during the scan. -/
theorem invariant (body : Block k d) (P : Nat → State k n → Prop)
    (advance : ∀ i t, P i.val t → P (i.val + 1) (body.run i t).val)
    (s : State k n) (start : P 0 s) : P (n / d) (body.scan s).1 :=
  V.Scan.invariant body.visit (fun i p => P i p.1)
    (fun i p h => advance i p.1 h) (s, 3) start

theorem scan_work (body : Block k d) (s : State k n) :
    (body.scan s).2 ≤ 3 + n / d * (body.cost + 2) := by
  simpa only [scan, Nat.min_self] using V.Scan.work_le false (fun _ => false)
    body.visit Prod.snd (body.cost + 2)
    (fun p _ i => Nat.add_le_add_left (Nat.add_le_add_right (body.run i p.1).paid 2) p.2)
    (s, 3) (n / d)

/-- The constant case of coefficient-wise grouped pricing. -/
def rate (body : Block k d) := (body.cost + 2 + d - 1) / d

theorem scan_paid (body : Block k d) (pos : 0 < d) (s : State k n) :
    (body.scan s).2 ≤ 3 + n * body.rate :=
  Nat.le_trans (scan_work body s)
    (Nat.add_le_add_left (Cost.group_paid (.lit (body.cost + 2)) pos n) _)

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
