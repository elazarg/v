import V.Core

namespace V.Symbolic

abbrev Frame (k : Nat) := Vector Word k
abbrev Check := StateT Nat (Except String)

/-- Symbolic execution is demanded only by an exact contract. Bound both
    branching work and expansion through assignments and helper calls. -/
def spend : Check Unit := do
  let n + 1 ← get | throw "exact result proof exceeded symbolic work limit"
  set n

private def inspect : WordTerm k → Check Unit
  | .lit _ | .arg _ => spend
  | .bin _ a b | .cmp _ a b | .minimum a b => do spend; inspect a; inspect b
  | .choose c a b => do spend; inspect c; inspect a; inspect b

abbrev Evidence (f : Frame k → Word) :=
  { t : WordTerm k // ∀ xs, t.eval xs = f xs }

abbrev Explain (f : Frame k → Word) := Check (Evidence f)

def prove (t : WordTerm k) (valid : ∀ xs, t.eval xs = f xs) : Explain f := do
  inspect t
  return ⟨t, valid⟩

def vars (k : Nat) : Vector (WordTerm k) k := Vector.ofFn WordTerm.arg

@[simp] theorem eval_vars (xs : Frame k) : (vars k).map (WordTerm.eval xs) = xs := by
  ext
  simp [vars, WordTerm.eval]

theorem map_cast (v : Vector α k) (h : k = j) (f : α → β) :
    (v.cast h).map f = (v.map f).cast h := by subst j; rfl

/-- A state edit transforms a desired output expression into one over
    the incoming frame. Nothing in the runtime depends on this transform. -/
structure Change (k j : Nat) where
  code : Core.Code (Frame k) (Frame j)
  pull : ∀ t : WordTerm j, Explain fun xs => t.eval (code.run xs).val

def Change.identity (k : Nat) : Change k k :=
  ⟨.pure id 0, fun t => prove t fun _ => rfl⟩

def Change.seq (a : Change k j) (b : Change j m) : Change k m where
  code := a.code.seq b.code
  pull t := do
    let mid ← b.pull t
    let start ← a.pull mid.val
    return ⟨start.val, fun xs => (start.property xs).trans (mid.property _)⟩

structure Test (k : Nat) where
  code : Core.Code (Frame k) Bool
  derive : Check { t : WordTerm k // ∀ xs, ((t.eval xs).val != 0) = (code.run xs).val }

theorem branch_val (c : Core.Code α Bool) (a b : Core.Code α β) (xs : α) :
    ((c.branch a b).run xs).val =
      if (c.run xs).val then (a.run xs).val else (b.run xs).val := by
  simp only [Core.Code.branch, Timed.bind]
  split <;> rfl

/-- Two continuations distinguish a break from an advance. Both see the
    frame after all edits preceding the decision. -/
def resume (more done : WordTerm k) (s : Frame k × Bool) :=
  if s.2 then more.eval s.1 else done.eval s.1

structure Visit (k : Nat) where
  code : Core.Code (Frame k) (Frame k × Bool)
  pull : ∀ more done : WordTerm k, Explain fun xs => resume more done (code.run xs).val

def Visit.exit (b : Bool) : Visit k where
  code := .pure (·, b) 1
  pull more done := prove (if b then more else done) fun _ => by cases b <;> rfl

def Visit.prepend (a : Change k k) (v : Visit k) : Visit k where
  code := a.code.seq v.code
  pull more done := do
    let mid ← v.pull more done
    let start ← a.pull mid.val
    return ⟨start.val, fun xs => (start.property xs).trans (mid.property _)⟩

def Visit.branch (c : Test k) (a b : Visit k) : Visit k where
  code := .branch c.code a.code b.code
  pull more done := do
    spend
    let t ← c.derive
    let y ← a.pull more done
    let n ← b.pull more done
    prove (.choose t.val y.val n.val) fun xs => by
      simp only [WordTerm.eval, Word.select, t.property, branch_val]
      split
      · exact y.property xs
      · exact n.property xs

private theorem visit_val (v : Visit k) (s : Frame k) (n : Nat) :
    (Core.Model.visits v.code.program.eval s (n + 1)).1 =
      let out := (v.code.run s).val
      if out.2 then (Core.Model.visits v.code.program.eval out.1 n).1 else out.1 := by
  rw [Core.Model.visits, ← v.code.agrees]
  dsimp
  split <;> rfl

private abbrev Iterated (v : Visit k) (done : WordTerm k) (n : Nat) :=
  Evidence fun xs => done.eval (Core.Model.visits v.code.program.eval xs n).1

/-- Build the postcondition from the last visit backwards. Tail recursion
    lets symbolic fuel stop even a billion-visit declaration safely. -/
private def unwind (v : Visit k) (done : WordTerm k) (n i : Nat) (more : Iterated v done i) :
    Check (Iterated v done (i + n)) :=
  match n with
  | 0 => pure more
  | n + 1 => do
    spend
    let one ← v.pull more.val done
    let next : Iterated v done (i + 1) := ⟨one.val, fun xs => by
      simp only [one.property, visit_val]
      simp only [resume, more.property]
      split <;> rfl⟩
    (show i + 1 + n = i + (n + 1) by omega) ▸ unwind v done n (i + 1) next

def Visit.loop (n : Nat) (v : Visit k) : Change k k where
  code := .loop n v.code
  pull done := do
    let r ← unwind v done n 0 ⟨done, fun _ => rfl⟩
    return ⟨r.val, fun xs => by
      have h := congrArg Prod.fst ((Core.Code.loop n v.code).agrees xs)
      refine (r.property xs).trans ?_
      rw [Nat.zero_add]
      exact congrArg (WordTerm.eval · done) h.symm⟩

end V.Symbolic
