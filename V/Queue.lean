import Std

namespace V

structure Queue where
  back : List Nat := []
  front : List Nat := []
  deriving Repr, Inhabited

namespace Queue

def empty : Queue := {}

def items (q : Queue) : List Nat := q.front ++ q.back.reverse

def size (q : Queue) : Nat := q.front.length + q.back.length

def potential (q : Queue) : Nat := 2 * q.back.length

def push (q : Queue) (v : Nat) : Queue :=
  { q with back := v :: q.back }

/-- Move one element per iteration, charging one unit to remove it
from the back and one to prepend it to the new front. -/
private def transfer : List Nat → List Nat → Nat → List Nat × Nat
  | [], front, spent => (front, spent)
  | x :: xs, front, spent => transfer xs (x :: front) (spent + 2)

private theorem transfer_eq (back front : List Nat) (spent : Nat) :
    transfer back front spent = (back.reverse ++ front, spent + 2 * back.length) := by
  induction back generalizing front spent with
  | nil => simp [transfer]
  | cons x xs ih =>
    rw [transfer, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    congr 1
    omega

/-- Build a new front from the back stack, returning the transfer charge. -/
def rebalance (q : Queue) : List Nat × Nat := transfer q.back [] 0

/-- The transfers reverse the back stack and spend two units per element. -/
theorem rebalance_eq (q : Queue) :
    q.rebalance = (q.back.reverse, 2 * q.back.length) := by
  simp [rebalance, transfer_eq]

def pop (q : Queue) : Option (Nat × Queue) :=
  match q.front with
  | v :: rest => some (v, { q with front := rest })
  | [] =>
    match q.rebalance.1 with
    | [] => none
    | v :: rest => some (v, { front := rest })

def popWork (q : Queue) : Nat :=
  match q.front with
  | [] => 1 + 2 * q.back.length
  | _ :: _ => 1

theorem push_items (q : Queue) (v : Nat) : (q.push v).items = q.items ++ [v] := by
  simp [push, items, List.reverse_cons, List.append_assoc]

theorem push_size (q : Queue) (v : Nat) : (q.push v).size = q.size + 1 := by
  simp [push, size, Nat.add_assoc]

theorem push_potential (q : Queue) (v : Nat) : (q.push v).potential = q.potential + 2 := by
  simp [push, potential, Nat.mul_succ]

theorem pop_items {q q' : Queue} {v : Nat} (h : q.pop = some (v, q')) :
    q.items = v :: q'.items := by
  cases q with
  | mk back front =>
    cases front with
    | cons head tail =>
      simp [pop] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | nil =>
      cases hr : back.reverse with
      | nil => simp [pop, rebalance_eq, hr] at h
      | cons head tail =>
        simp [pop, rebalance_eq, hr] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [items, hr]

theorem items_length (q : Queue) : q.items.length = q.size := by
  simp [items, size]

theorem pop_size {q q' : Queue} {v : Nat} (h : q.pop = some (v, q')) :
    q'.size + 1 = q.size := by
  have hLength := congrArg List.length (pop_items h)
  simpa [items_length] using hLength.symm

theorem pop_balance {q q' : Queue} {v : Nat} (h : q.pop = some (v, q')) :
    q.potential + 1 = q.popWork + q'.potential := by
  cases q with
  | mk back front =>
    cases front with
    | cons head tail =>
      simp [pop] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [potential, popWork, Nat.add_comm]
    | nil =>
      cases hr : back.reverse with
      | nil => simp [pop, rebalance_eq, hr] at h
      | cons head tail =>
        simp [pop, rebalance_eq, hr] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [potential, popWork, Nat.add_comm]

theorem pop_of_size_pos {q : Queue} (h : 0 < q.size) :
    ∃ v q', q.pop = some (v, q') := by
  cases q with
  | mk back front =>
    cases front with
    | cons head tail => exact ⟨head, { back, front := tail }, rfl⟩
    | nil =>
      cases hr : back.reverse with
      | nil => simp [size, ← List.length_reverse (as := back), hr] at h
      | cons head tail =>
        exact ⟨head, { front := tail }, by simp [pop, rebalance_eq, hr]⟩

end Queue
end V
