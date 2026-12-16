import V.VisitEvidence
import V.WordCore

namespace V.Borrow.Indexed

/-- The address checker supplies a safe location and its price. The model
    reads and writes the initialized vector and interprets word programs
    without consulting the executable action or its receipt. -/
structure ModeledAction (k : Nat) (scope : Nat → Type) where
  action : Action k scope
  model : {n : Nat} → scope n → Core.Model (State k n) (State k n)
  agrees : ∀ {n} (ctx : scope n) (s : State k n),
    ((action.run ctx s).val, (action.run ctx s).spent) = model ctx s

structure Single (k : Nat) (scope : Nat → Type) extends ModeledAction k scope where
  target : Option (Fin k)
  preserves : ∀ i, target ≠ some i → ∀ {n} (ctx : scope n) (s : State k n),
    (action.run ctx s).val.vars[i] = s.vars[i]

variable {k : Nat} {scope : Nat → Type}

def Single.instruction (e : Single k scope) : Instruction k scope :=
  ⟨e.action, e.target, e.preserves⟩

def ModeledAction.skip : ModeledAction k scope :=
  ⟨.skip, fun _ s => (s, 0), fun _ _ => rfl⟩

def ModeledAction.seq (a b : ModeledAction k scope) : ModeledAction k scope where
  action := a.action.seq b.action
  model ctx := Core.Model.seq (a.model ctx) (b.model ctx)
  agrees ctx s := by simp only [Core.Model.seq, ← a.agrees, ← b.agrees, Action.seq, Timed.bind]

namespace Single

def load (a : Location scope) (i : Fin k) : Single k scope where
  action := .load a i
  model ctx s := ({ s with vars := s.vars.set i.val s.data[a.read ctx] i.isLt }, a.cost + 1)
  agrees _ _ := rfl
  target := some i
  preserves j h _ _ s := untouched i j s.vars _ h

def swap (a b : Location scope) : Single k scope where
  action := .swap a b
  model ctx s :=
    let i := a.read ctx
    let j := b.read ctx
    ({ s with data := s.data.swap i.val j.val i.isLt j.isLt }, a.cost + b.cost + 4)
  agrees _ _ := rfl
  target := none
  preserves _ _ _ _ _ := rfl

def store (a : Location scope) (v : WordCore.Value (Vector Word k)) : Single k scope where
  action := .store a v.code.run
  model ctx s :=
    let i := a.read ctx
    let (w, ticks) := v.code.program.eval s.vars
    ({ s with data := s.data.set i.val w i.isLt }, a.cost + ticks + 1)
  agrees ctx s := by rw [← v.code.agrees]; rfl
  target := none
  preserves _ _ _ _ _ := rfl

def assign (i : Fin k) (v : WordCore.Value (Vector Word k)) : Single k scope where
  action := .assign i v.code.run
  model _ s :=
    let (w, ticks) := v.code.program.eval s.vars
    ({ s with vars := s.vars.set i.val w i.isLt }, ticks + 1)
  agrees ctx s := by rw [← v.code.agrees]; rfl
  target := some i
  preserves j h _ _ s := untouched i j s.vars _ h

end Single
end V.Borrow.Indexed
