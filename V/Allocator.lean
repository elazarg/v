import V.Job
import V.Queue
import V.Linear

namespace V

/-- Each handle owns its complete storage, task slot and private credits. -/
inductive Asset where
  | word (value : Word)
  | queue (q : Queue)
  | job (j : Job)
  | buffer (b : Buffer)
  | linear (p : Linear.Port) (value : p.El)

def Asset.cells : Asset → Nat
  | .word _ => 1
  | .queue q => 1 + q.size
  | .job _ => 0
  | .buffer b => 1 + b.capacity
  | .linear _ v => Owned.cells v

def Asset.slots : Asset → Nat
  | .word _ | .queue _ | .buffer _ | .linear .. => 0
  | .job _ => 1

def Asset.held : Asset → Nat
  | .queue q => q.potential
  | .job j => j.fuel
  | .word _ | .buffer _ => 0
  | .linear _ v => Owned.held v

/-- Only a bare array returns to the ordinary pool API. Even a wrapper
    holding zero credits must be consumed through its nominal interface. -/
def Asset.ofOwner : (p : Linear.Port) → p.El → Asset
  | .array, b => .buffer b
  | p, v => .linear p v

@[simp] theorem Asset.owner_held (p : Linear.Port) (v : p.El) :
    (Asset.ofOwner p v).held = Owned.held v := by cases p <;> rfl

@[simp] theorem Asset.owner_cells (p : Linear.Port) (v : p.El) :
    (Asset.ofOwner p v).cells = Owned.cells v := by cases p <;> rfl

abbrev Binding := String × Asset

/-- Names are the only handles available to a pool. All live names are unique. -/
structure Store where
  live : List Binding
  unique : (live.map Prod.fst).Nodup

namespace Store

def empty : Store := ⟨[], by simp⟩

def Fresh (s : Store) (name : String) := name ∉ s.live.map Prod.fst

instance (s : Store) (name : String) : Decidable (s.Fresh name) :=
  inferInstanceAs (Decidable (name ∉ s.live.map Prod.fst))

def put (s : Store) (name : String) (a : Asset) (h : s.Fresh name) : Store :=
  ⟨(name, a) :: s.live, List.nodup_cons.mpr ⟨h, s.unique⟩⟩

def total (s : Store) (metric : Asset → Nat) : Nat :=
  (s.live.map (fun pair => metric pair.2)).sum

def cells (s : Store) := s.total Asset.cells
def slots (s : Store) := s.total Asset.slots
def held (s : Store) := s.total Asset.held

@[simp] theorem total_put (s : Store) (name : String) (a : Asset) (h : s.Fresh name)
    (m : Asset → Nat) : (s.put name a h).total m = m a + s.total m := by
  simp [total, put]

/-- Extracting an owner separates its entire asset from the residual store. -/
structure Taken (s : Store) (name : String) where
  asset : Asset
  rest : Store
  gone : rest.Fresh name
  split : s.live.Perm ((name, asset) :: rest.live)

theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b xs => simp only [List.sum_cons]; omega
  | trans _ _ ha hb => exact ha.trans hb

theorem Taken.total_eq {s : Store} {name : String} (t : Taken s name) (m : Asset → Nat) :
    s.total m = m t.asset + t.rest.total m := by
  simpa [total] using sum_perm (t.split.map (fun p => m p.2))

theorem Taken.held_eq {s : Store} {name : String} (t : Taken s name) :
    s.held = t.asset.held + t.rest.held := t.total_eq _

private def pluck (name : String) (xs : List Binding) :
    Option { pair : Asset × List Binding // xs.Perm ((name, pair.1) :: pair.2) } :=
  match xs with
  | [] => none
  | (key, item) :: tail =>
    if h : key = name then
      some ⟨(item, tail), by subst key; exact .refl _⟩
    else do
      let found ← pluck name tail
      return ⟨(found.val.1, (key, item) :: found.val.2),
        (found.property.cons (key, item)).trans (.swap _ _ _)⟩

def take (s : Store) (name : String) : Except String (Taken s name) := do
  let some result := pluck name s.live
    | throw s!"no live handle '{name}'"
  have h := (result.property.map Prod.fst).nodup_iff.mp s.unique
  have parts := List.nodup_cons.mp h
  return ⟨result.val.1, ⟨result.val.2, parts.2⟩, parts.1, result.property⟩

/-- A binding installed at the front can be consumed without disturbing
    any later bindings, even their order. -/
theorem take_head {s : Store} {name : String} {asset : Asset} {tail : List Binding}
    (head : s.live = (name, asset) :: tail) :
    ∃ t, s.take name = .ok t ∧ t.asset = asset ∧ t.rest.live = tail := by
  cases s with
  | mk live unique =>
    change live = _ at head
    subst live
    simp only [take, pluck, ↓reduceDIte]
    exact ⟨_, rfl, rfl, rfl⟩

/-- Even a failed attempt to use an old handle cannot recover a second asset. -/
theorem take_fresh {s : Store} {name : String} (h : s.Fresh name) :
    ∀ t, s.take name ≠ .ok t := by
  intro t
  exact False.elim (h ((t.split.map Prod.fst).mem_iff.mpr (by simp)))

end Store
end V
