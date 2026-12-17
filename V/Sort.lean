import Std

/-!
# Sorting closed inputs in the kernel

Lean's list merge and merge sort use well-founded recursion. For data
read from an embedded file, use list length as explicit recursion fuel.
Both functions agree with the standard library for every comparator.
Compiled checking keeps Lean's optimized merge sort.
-/
namespace V
namespace Sorting
variable {α : Type u} (le : α → α → Bool)

def merge : Nat → List α → List α → List α
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | n+1, x :: xs, y :: ys =>
    if le x y then x :: merge n xs (y :: ys) else y :: merge n (x :: xs) ys

theorem merge_eq (n : Nat) (xs ys : List α) (h : xs.length + ys.length ≤ n) :
    merge le n xs ys = xs.merge ys le := by
  induction n generalizing xs ys with
  | zero =>
    have : xs = [] := by simp only [← List.length_eq_zero_iff]; omega
    simp [this, merge]
  | succ n ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        simp only [merge, List.cons_merge_cons, List.length_cons] at *
        split <;> exact congrArg _ (ih _ _ (by simp only [List.length_cons]; omega))

def sort : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x :: y :: xs =>
    let parts := List.MergeSort.Internal.splitInTwo ⟨x :: y :: xs, rfl⟩
    merge le (x :: y :: xs).length (sort n parts.1.val) (sort n parts.2.val)

theorem sort_eq (n : Nat) (xs : List α) (h : xs.length ≤ n) :
    sort le n xs = xs.mergeSort le := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using h
    simp [this, sort]
  | succ n ih =>
    match xs with
    | [] => simp [sort]
    | [x] => simp [sort]
    | x :: y :: xs =>
      let parts := List.MergeSort.Internal.splitInTwo ⟨x :: y :: xs, rfl⟩
      have left := parts.1.property
      have right := parts.2.property
      simp only [List.length_cons] at h left right
      rw [sort, List.mergeSort]
      dsimp only
      rw [ih parts.1.val (by omega), ih parts.2.val (by omega), merge_eq]
      simp only [List.length_mergeSort, List.length_cons]
      change parts.1.val.length + parts.2.val.length ≤ _
      omega

end Sorting

def stableSort {α : Type u} (xs : List α) (le : α → α → Bool) : List α := Sorting.sort le xs.length xs

theorem stableSort_eq (xs : List α) (le : α → α → Bool) :
    stableSort xs le = xs.mergeSort le := Sorting.sort_eq le _ _ (Nat.le_refl _)

@[csimp] theorem stableSort_fast : @stableSort = @List.MergeSort.Internal.mergeSortTR₂ := by
  rw [← List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂]
  exact funext fun _ => funext fun xs => funext (stableSort_eq xs)

end V
