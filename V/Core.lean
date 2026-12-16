import V.PoolSyntax
import V.Traversal

namespace V.Core

/-- Unpriced semantics. Only the observations (result and actual ticks)
    appear here. Both arms of a fork run on the original input, whereas
    a test evaluates just the selected arm. -/
abbrev Model (α β : Type) := α → β × Nat

namespace Model

def seq (f : Model α β) (g : Model β γ) : Model α γ := fun x =>
  let (y, a) := f x
  let (z, b) := g y
  (z, a + b)

def fork (f : Model α β) (g : Model α γ) : Model α (β × γ) := fun x =>
  let (y, a) := f x
  let (z, b) := g x
  ((y, z), a + b)

def branch (test : Model α Bool) (yes no : Model α β) : Model α β := fun x =>
  let (take, a) := test x
  let (y, b) := if take then yes x else no x
  (y, a + b)

/-- A visit returns its edited state and whether to continue. A break
    commits the edits. Count work on the way back, with no accumulator. -/
def visits (body : Model α (α × Bool)) (x : α) : Nat → α × Nat
  | 0 => (x, 0)
  | n + 1 =>
    let ((y, more), a) := body x
    if more then
      let (z, b) := visits body y n
      (z, a + b)
    else (y, a)

def loop (n : Nat) (body : Model α (α × Bool)) : Model α α := fun x =>
  let (y, a) := visits body x n
  (y, 2 + a)

end Model

/-- Typed core syntax. The reference evaluator has no access to the
    compiled function, its cost, its range analysis or its proofs. -/
inductive Program : Type → Type → Type 1 where
  | primitive (f : α → β) (ticks : Nat) : Program α β
  | call (callee : Model α β) : Program α β
  | seq (a : Program α β) (b : Program β γ) : Program α γ
  | fork (a : Program α β) (b : Program α γ) : Program α (β × γ)
  | branch (test : Program α Bool) (yes no : Program α β) : Program α β
  | loop (n : Nat) (body : Program α (α × Bool)) : Program α α

def Program.eval : Program α β → Model α β
  | .primitive f ticks => fun x => (f x, ticks)
  | .call callee => callee
  | .seq a b => Model.seq a.eval b.eval
  | .fork a b => Model.fork a.eval b.eval
  | .branch test yes no => Model.branch test.eval yes.eval no.eval
  | .loop n body => Model.loop n body.eval

/-- The executable only needs the static summary and the timed function.
    The interpretation and agreement proof compose alongside them. -/
structure Code (α β : Type) where
  cost : Nat
  varies : Bool
  run : α → Timed β cost
  program : Program α β
  agrees : ∀ x, ((run x).val, (run x).spent) = program.eval x

namespace Code

theorem paid (c : Code α β) (x : α) : (c.program.eval x).2 ≤ c.cost := by
  rw [← c.agrees]
  exact (c.run x).paid

def pure (f : α → β) (ticks : Nat) : Code α β :=
  ⟨ticks, false, fun x => .full (f x) ticks, .primitive f ticks, fun _ => rfl⟩

def seq (a : Code α β) (b : Code β γ) : Code α γ where
  cost := a.cost + b.cost
  varies := a.varies || b.varies
  run x := (a.run x).bind b.run
  program := .seq a.program b.program
  agrees x := by simp only [Program.eval, Model.seq, ← a.agrees, ← b.agrees, Timed.bind]

def fork (a : Code α β) (b : Code α γ) : Code α (β × γ) where
  cost := a.cost + b.cost
  varies := a.varies || b.varies
  run x := (a.run x).bind fun y => (b.run x).map (y, ·)
  program := .fork a.program b.program
  agrees x := by simp only [Program.eval, Model.fork, ← a.agrees, ← b.agrees, Timed.bind, Timed.map]

def branch (test : Code α Bool) (yes no : Code α β) : Code α β where
  cost := test.cost + max yes.cost no.cost
  varies := true
  run x := (test.run x).bind fun take =>
    if take then
      let r := yes.run x
      ⟨r.val, r.spent, Nat.le_trans r.paid (Nat.le_max_left ..)⟩
    else
      let r := no.run x
      ⟨r.val, r.spent, Nat.le_trans r.paid (Nat.le_max_right ..)⟩
  program := .branch test.program yes.program no.program
  agrees x := by
    simp only [Program.eval, Model.branch, ← test.agrees, ← yes.agrees, ← no.agrees, Timed.bind]
    split <;> rfl

open Borrow.Traversal

private def step (body : Code α (α × Bool)) : Step (α × Bool)
  | (_, false) => none
  | (x, true) =>
    let r := body.run x
    some (r.val, r.spent)

private theorem step_paid (body : Code α (α × Bool)) (x y : α × Bool) (c : Nat)
    (h : step body x = some (y, c)) : c ≤ body.cost := by
  rcases x with ⟨x, _ | _⟩
  · contradiction
  · cases h
    exact (body.run x).paid

private theorem loop_agrees (body : Code α (α × Bool)) (x : α) (spent n : Nat) :
    let r := Borrow.Traversal.run (step body) (x, true) spent n
    let s := Model.visits body.program.eval x n
    (r.1.1, r.2) = (s.1, spent + s.2) := by
  induction n generalizing x spent with
  | zero => simp [Borrow.Traversal.run, Model.visits]
  | succ n ih =>
    rw [Borrow.Traversal.run, Model.visits, ← body.agrees]
    cases eq : body.run x with
    | mk val ticks h =>
      rcases val with ⟨y, _ | _⟩
      · simp [step, eq, stopped (step := step body) (s := (y, false)) rfl]
      · simpa [step, eq, Nat.add_assoc] using ih y (spent + ticks)

def loop (n : Nat) (body : Code α (α × Bool)) : Code α α where
  cost := 2 + body.cost * n
  varies := true
  run x :=
    let r := Borrow.Traversal.run (step body) (x, true) 2 n
    ⟨r.1.1, r.2, Borrow.Traversal.paid (step_paid body) ..⟩
  program := .loop n body.program
  agrees x := loop_agrees body x 2 n

end Code
end V.Core
