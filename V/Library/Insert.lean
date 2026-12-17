import V.Loan.Each

/-!
# Insertion by carrying a word through a vector

The comparison is strict, so equal words precede the new one. The
maximum sentinel makes room for the last carry, even at UINT32_MAX.
The proof works over unsigned words with no bound on the list length.
-/
namespace V.Library.Insert
open Scalar Loan

def insertRight (value : Word) : List Word → List Word
  | [] => [value]
  | x :: xs => if x > value then value :: x :: xs else x :: insertRight value xs

abbrev Sorted (xs : List Word) := xs.Pairwise (· ≤ ·)

theorem insert_perm (v : Word) (xs : List Word) :
    (insertRight v xs).Perm (v :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [insertRight]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap v x xs)

theorem insert_sorted (v : Word) {xs : List Word} (h : Sorted xs) :
    Sorted (insertRight v xs) := by
  induction xs with
  | nil => simp [Sorted, insertRight]
  | cons x xs ih =>
    obtain ⟨least, tail⟩ := List.pairwise_cons.mp h
    rw [insertRight]
    split
    · rename_i lt
      apply List.pairwise_cons.mpr
      refine ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | member
      · exact BitVec.le_of_lt lt
      · exact BitVec.le_trans (BitVec.le_of_lt lt) (least z member)
    · rename_i le
      refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
      intro z hz
      rcases List.mem_cons.mp ((insert_perm v xs).mem_iff.mp hz) with rfl | member
      · exact BitVec.not_lt.mp le
      · exact least _ member

def carry (v x : Word) := if x > v then (v,x) else (x,v)

def sentinel : Word := 4294967295

private theorem last (v : Word) : (carry v sentinel).1 = v := by
  unfold carry
  split
  · rfl
  · rename_i le
    change sentinel = v
    apply BitVec.eq_of_toNat_eq
    have mx : sentinel.toNat = 4294967295 := rfl
    have h := v.isLt
    rw [gt_iff_lt, BitVec.lt_def] at le
    omega

/-- Even when the order precondition is violated, no input word is lost
and the newly supplied word occurs once more. -/
theorem scan_perm (v : Word) (xs : List Word) :
    (Each.scan carry v (xs ++ [sentinel])).Perm (v :: xs) := by
  induction xs generalizing v with
  | nil => simp [Each.scan, last]
  | cons x xs ih =>
    rw [List.cons_append, Each.scan]
    by_cases lt : x > v
    · simpa only [carry, ite_eq_left lt] using (ih x).cons v
    · simpa only [carry, ite_eq_right lt] using ((ih v).cons x).trans (.swap v x xs)

private theorem shift (v : Word) {xs : List Word} (h : Sorted (v :: xs)) :
    Each.scan carry v (xs ++ [sentinel]) = v :: xs := by
  induction xs generalizing v with
  | nil => simp [Each.scan, last]
  | cons x xs ih =>
    obtain ⟨least, tail⟩ := List.pairwise_cons.mp h
    have le := least x List.mem_cons_self
    have eq : carry v x = (v,x) := by
      unfold carry
      split
      · rfl
      · rename_i no
        rw [BitVec.le_antisymm le (BitVec.not_lt.mp no)]
    simp [Each.scan, eq, ih _ tail]

theorem scan_insert (v : Word) {xs : List Word} (h : Sorted xs) :
    Each.scan carry v (xs ++ [sentinel]) = insertRight v xs := by
  induction xs with
  | nil => simp [Each.scan, last, insertRight]
  | cons x xs ih =>
    by_cases lt : x > v
    · simp [Each.scan, carry, lt, insertRight, shift x h]
    · simp [Each.scan, carry, lt, insertRight, ih (List.pairwise_cons.mp h).2]

/-- Resolved code of the private loan. The source proof checks that this
exact block occurs inside the exported procedure. -/
def step : Block :=
  .branch (.word (.bin .gt (.var "item") (.var "carry")))
    (.seq (.act (.assign "displaced" (.var "item")))
      (.seq (.act (.assign "item" (.var "carry")))
        (.act (.assign "carry" (.var "displaced"))))) .skip

def place : Func :=
  let body : Block := .seq (.act (.assign "displaced" (.lit 0)))
    (.loop (Each.loop "item") step)
  ⟨"place","xs",[],["carry"],false,body,by decide +kernel, .exact _⟩

private def remembers (env : Env) (v : Word) := env "carry" = v

private theorem visit : Each.Visit "item" step carry remembers := by
  intro n s v x k active mem
  change s.locals.getD "carry" 0#32 = v at mem
  by_cases h : v < x <;>
    simp [step, Block.compile, Prog.run, Prog.thenRun, sem, State.test, State.act,
      Expr.eval, Expr.run, Bin.eval, flag, State.env, State.put, Std.HashMap.getD_insert,
      active, mem, h, carry, remembers]

theorem place_run (v : Word) (xs : List Word) :
    (place.run xs [] [v]).1 = Each.scan carry v xs := by
  let s := (place.initial xs [] [v]).put "displaced" 0
  have mem : remembers s.env v := by
    simp [remembers, s, Func.initial, place, Scope.start, State.put, State.env,
      Std.HashMap.getD_insert]
  have run := Each.run visit s v ((Usage.tick 2).cells.remaining 0) rfl rfl mem
  have data : s.data.toList = xs := by simp [s, State.put, Func.initial]
  rw [data] at run
  exact run

end V.Library.Insert
