import V.TerminalSyntax
import V.Job

namespace V.Terminal

/-- Output is accumulated backwards within one turn. Only the registers persist. -/
structure Screen (k : Nat) where
  regs : Vector Nat k
  output : List String := []
  stopped : Bool := false

structure Trace (k : Nat) where
  screen : Screen k
  work : Nat
  frames : Nat

/-- Both bounds apply to every possible argument and initial register file. -/
structure Block (k : Nat) where
  steps : Nat
  frames : Nat
  run : Nat → Screen k → Trace k
  safe : ∀ a s, (run a s).work ≤ steps ∧ (run a s).frames ≤ frames

variable {k : Nat}

/-- A dynamic size is evaluated once, before a call or before loop entry. -/
structure SizeArg (k : Nat) where
  limit : Nat
  steps : Nat
  read : Nat → Vector Nat k → Nat
  bounded : ∀ a regs, read a regs ≤ limit

namespace Block

def fixed (cost : Nat) (f : Nat → Screen k → Screen k) : Block k where
  steps := cost
  frames := 0
  run a s := ⟨f a s, cost, 0⟩
  safe _ _ := ⟨Nat.le_refl _, Nat.le_refl _⟩

private def append (t : Trace k) (b : Block k) (a overhead : Nat) : Trace k :=
  let u := b.run a t.screen
  ⟨u.screen, t.work + overhead + u.work, max t.frames u.frames⟩

private theorem append_safe (t : Trace k) (b : Block k) (a overhead : Nat) :
    (append t b a overhead).work ≤ t.work + overhead + b.steps ∧
    (append t b a overhead).frames ≤ max t.frames b.frames := by
  have := b.safe a t.screen
  simp only [append]
  omega

def seq (x y : Block k) : Block k where
  steps := x.steps + y.steps
  frames := max x.frames y.frames
  run a s :=
    let t := x.run a s
    if t.screen.stopped then t else append t y a 0
  safe a s := by
    have := x.safe a s
    have := append_safe (x.run a s) y a 0
    dsimp only
    split <;> omega

def branch (test : Nat → Vector Nat k → Bool) (cost : Nat) (x y : Block k) :
    Block k where
  steps := cost + max x.steps y.steps
  frames := max x.frames y.frames
  run a s :=
    let b := if test a s.regs then x else y
    append ⟨s, 0, 0⟩ b a cost
  safe a s := by
    have hx := append_safe ⟨s, 0, 0⟩ x a cost
    have hy := append_safe ⟨s, 0, 0⟩ y a cost
    dsimp only at *
    split <;> omega

/-- Tail recursion keeps the size of the compiled program independent of n. -/
private def loop (b : Block k) (a : Nat) : Nat → Trace k → Trace k
  | 0, t => t
  | n+1, t => if t.screen.stopped then t else loop b a n (append t b a 1)

private theorem loop_safe (b : Block k) (a n : Nat) (t : Trace k) :
    (loop b a n t).work ≤ t.work + n * (1 + b.steps) ∧
    (loop b a n t).frames ≤ max t.frames b.frames := by
  induction n generalizing t with
  | zero => simp [loop, Nat.le_max_left]
  | succ n ih =>
    rw [loop, Nat.succ_mul]
    split
    · omega
    · have := ih (append t b a 1)
      have := append_safe t b a 1
      omega

def times (n : SizeArg k) (b : Block k) : Block k where
  steps := n.steps + 1 + n.limit * (1 + b.steps)
  frames := if n.limit = 0 then 0 else b.frames
  run a s := loop b a (n.read a s.regs) ⟨s, n.steps + 1, 0⟩
  safe a s := by
    have h := n.bounded a s.regs
    have hm := Nat.mul_le_mul_right (1 + b.steps) h
    have hs := loop_safe b a (n.read a s.regs) ⟨s, n.steps + 1, 0⟩
    dsimp only at *
    split
    · have hz : n.read a s.regs = 0 := by omega
      rw [hz, loop]
      simp
    · omega

private def ceiling (e : Entry) (n : Nat) :=
  max (e.bound.eval n 0) (e.bound.eval n 1)

private theorem covered (e : Entry) {m n : Nat} (h : m ≤ n) (x : Nat) :
    e.bound.eval m x ≤ ceiling e n := by
  apply Nat.le_trans (Cost.eval_mono (e.bound.get x) h)
  simp [ceiling, Cases.eval, Split.get]
  split <;> omega

/-- Reserve the larger entry case statically. At runtime give the callee its
    applicable contract, and charge only the work shown by the returned fuel. -/
private def invoke (e : Entry) (n x cost : Nat) (dest : Fin k) (s : Screen k) : Trace k :=
  let j : Job := ⟨e, n, x, e.bound.eval n x⟩
  let out := j.dispatch e.frames (Nat.le_refl _) (Nat.le_refl _)
  ⟨{ s with regs := s.regs.set dest.val out.result dest.isLt },
    cost + (j.fuel - out.left), 1 + e.frames⟩

private theorem invoke_exact (e : Entry) (n x cost : Nat) (dest : Fin k) (s : Screen k) :
    (invoke e n x cost dest s).work = cost + e.code.work n x := by
  let j : Job := ⟨e, n, x, e.bound.eval n x⟩
  let out := j.dispatch e.frames (Nat.le_refl _) (Nat.le_refl _)
  have h : out.left + e.code.work n x = j.fuel := out.accounted
  change cost + (j.fuel - out.left) = _
  omega

def call (e : Entry) (n : SizeArg k) (cost : Nat) (x : Nat → Vector Nat k → Nat) (dest : Fin k) :
    Block k where
  steps := n.steps + cost + ceiling e n.limit
  frames := 1 + e.frames
  run a s := invoke e (n.read a s.regs) (x a s.regs) (n.steps + cost) dest s
  safe a s := by
    refine ⟨?_, Nat.le_refl _⟩
    rw [invoke_exact]
    exact Nat.add_le_add_left (Nat.le_trans (e.sound _ _).1 (covered e (n.bounded a s.regs) _)) _

end Block
end V.Terminal
