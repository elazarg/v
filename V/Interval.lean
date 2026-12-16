import V.Fact

/-!
# Bounds on a single observation

Every lower or upper bound describes the same natural number. To account
for a variable amount of work, use its upper bounds when subtracting it
from available space and its lower bounds when adding it to a prefix.
-/
namespace V.Static.Transfer
open Fact

def lower : Mark → Amount
  | .atom t _ => t
  | _ => .lit 0

def uppers : Mark → List Term
  | .atom _ us => us
  | _ => []

variable {root : Tree} {m w : Mark} {n k : Nat}

theorem lower_ok (h : Holds root m (.atom n)) : (lower m).eval root ≤ n := by
  cases m with
  | atom => exact h.1
  | _ => exact Nat.zero_le _

theorem uppers_ok (h : Holds root m (.atom n)) : ∀ u ∈ uppers m, n ≤ u.eval root := by
  cases m with
  | atom => exact h.2
  | _ => simp [uppers]

def atLeast (m : Mark) (k : Nat) : Mark :=
  .atom ((lower m).join (.lit k)) (uppers m)

theorem atLeast_ok (h : Holds root m (.atom n)) (le : k ≤ n) :
    Holds root (atLeast m k) (.atom n) := by
  refine ⟨?_, uppers_ok h⟩
  rw [Amount.eval_join]
  exact Nat.max_le.mpr ⟨lower_ok h, le⟩

def atMost (m : Mark) (k : Nat) : Mark :=
  .atom (lower m) (Upper.cap (.lit k :: uppers m))

theorem atMost_ok (h : Holds root m (.atom n)) (le : n ≤ k) :
    Holds root (atMost m k) (.atom n) := by
  refine ⟨lower_ok h, ?_⟩
  intro u hu
  rcases List.mem_cons.mp (Upper.mem_cap hu) with rfl | mem
  · exact le
  · exact uppers_ok h _ mem

private def shiftUpper (m : Mark) (take give : Nat) :=
  (uppers m).map fun t => t.shift take give

private theorem shiftUpper_ok (h : Holds root m (.atom n)) (take give : Nat) :
    ∀ u ∈ shiftUpper m take give, n - take + give ≤ u.eval root := by
  intro u hu
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hu
  rw [Term.eval_shift]
  have := uppers_ok h _ mem
  omega

/-- The same debit may release fewer units on an empty buffer. -/
def changeBy (m : Mark) (take least most : Nat) : Mark :=
  .atom ((lower m).shift take least) (shiftUpper m take most)

theorem changeBy_ok (h : Holds root m (.atom n)) (take least most : Nat)
    (lo : n - take + least ≤ k) (hi : k ≤ n - take + most) :
    Holds root (changeBy m take least most) (.atom k) := by
  refine ⟨?_, fun u hu => Nat.le_trans hi (shiftUpper_ok h take most u hu)⟩
  rw [Amount.eval_shift]
  have := lower_ok h
  omega

/-- Use the tightest constant ceiling when the symbolic language cannot
represent the difference or sum of two independent references. -/
def ceiling (m : Mark) : Option Nat :=
  ((uppers m).filterMap fun t => match t with
    | .lit u => some u
    | .ref .. => none).min?

theorem ceiling_ok (h : Holds root m (.atom n)) (yes : ceiling m = some k) : n ≤ k := by
  obtain ⟨t,mem,eq⟩ := List.mem_filterMap.mp (List.min?_mem yes)
  cases t with
  | lit a =>
    change some a = some k at eq
    cases eq
    exact uppers_ok h _ mem
  | ref => contradiction

private def addUpper (x y : Mark) : List Term :=
  match ceiling y with
  | some k => shiftUpper x 0 k
  | none => []

private theorem addUpper_ok (hx : Holds root m (.atom n)) (hy : Holds root w (.atom k)) :
    ∀ u ∈ addUpper m w, n + k ≤ u.eval root := by
  unfold addUpper
  split
  · rename_i limit yes
    have := ceiling_ok hy yes
    intro u mem
    exact Nat.le_trans (by omega : n + k ≤ n - 0 + limit) (shiftUpper_ok hx _ _ u mem)
  · simp

def add (m w : Mark) : Mark :=
  .atom ((lower m).addLower (lower w)) (Upper.cap (addUpper m w ++ addUpper w m))

theorem add_ok (hx : Holds root m (.atom n)) (hy : Holds root w (.atom k)) :
    Holds root (add m w) (.atom (n + k)) := by
  refine ⟨Nat.le_trans (Amount.eval_addLower root _ _) (Nat.add_le_add (lower_ok hx) (lower_ok hy)), ?_⟩
  intro u mem
  rcases List.mem_append.mp (Upper.mem_cap mem) with left | right
  · exact addUpper_ok hx hy u left
  · rw [Nat.add_comm]
    exact addUpper_ok hy hx u right

/-- Capacity may grow during a write, so spare only has a lower bound. -/
def available (m : Mark) (take : Nat) : Mark :=
  .atom ((lower m).shift take 0) []

theorem available_ok (h : Holds root m (.atom n)) (take : Nat) (lo : n - take ≤ k) :
    Holds root (available m take) (.atom k) := by
  refine ⟨?_, by simp⟩
  rw [Amount.eval_shift]
  exact Nat.le_trans (Nat.sub_le_sub_right (lower_ok h) _) lo

end V.Static.Transfer
