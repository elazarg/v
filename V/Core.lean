import V.PoolSyntax
import V.Scan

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

/-- Agreement for a cursor-independent visit suffices to compare a
    concrete scan with the recursive model. The model adds ticks on
    return and has no accumulator, stopping flag or loop counter state. -/
theorem visits_scan {σ : Type u} (body : Model α (α × Bool)) (stop : σ → Bool) (step : σ → Fin n → σ)
    (view : σ → α) (work : σ → Nat)
    (agree : ∀ s, stop s = false → ∀ i, let out := body (view s)
      let t := step s i
      view t = out.1.1 ∧ stop t = !out.1.2 ∧ work t = work s + out.2)
    (s : σ) (start : stop s = false) :
    let opt := Scan.run false stop step s n
    let ref := visits body (view s) n
    (view opt, work opt) = (ref.1, work s + ref.2) := by
  rw [Scan.run_fold]
  suffices ∀ xs : List (Fin n), let opt := xs.foldl (fun t i => if stop t then t else step t i) s
      let ref := visits body (view s) xs.length
      (view opt, work opt) = (ref.1, work s + ref.2) by
    simpa only [Scan.length_schedule, Nat.min_self] using this (Scan.schedule false n n)
  intro xs
  induction xs generalizing s with
  | nil => simp [visits]
  | cons i xs ih =>
    obtain ⟨value, more, ticks⟩ := agree s start i
    simp only [List.foldl_cons, start, Bool.false_eq_true, ↓reduceIte, List.length_cons, visits]
    cases h : (body (view s)).1.2
    · simp only [h, Bool.not_false] at more
      rw [Scan.frozen more step xs]
      simp [value, ticks]
    · simp only [h, Bool.not_true] at more
      simpa only [value, ticks, Nat.add_assoc, ↓reduceIte] using ih _ more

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

private def visit (body : Code α (α × Bool)) (p : (α × Bool) × Nat) (_ : Fin n) :
    (α × Bool) × Nat :=
  let out := body.run p.1.1
  (out.val, p.2 + out.spent)

def loop (n : Nat) (body : Code α (α × Bool)) : Code α α where
  cost := 2 + body.cost * n
  varies := true
  run x :=
    let start := ((x, true), 2)
    let out := Scan.run false (fun p => !p.1.2) (visit (n := n) body) start n
    ⟨out.1.1, out.2, by
      have h := Scan.work_le false (fun p => !p.1.2) (visit (n := n) body) Prod.snd body.cost
        (fun p _ _ => Nat.add_le_add_left (body.run p.1.1).paid _) start n
      rw [Nat.min_self, Nat.mul_comm] at h
      exact h⟩
  program := .loop n body.program
  agrees x := Model.visits_scan body.program.eval (fun p => !p.1.2) (visit (n := n) body)
    (fun p => p.1.1) Prod.snd (by
      intro p _ i
      simp only [← body.agrees, visit, and_self]) ((x, true), 2) rfl

end Code
end V.Core
