import V.LinearTime

namespace V.Linear

/-- A nonempty maximum of nonnegative price expressions. -/
structure Upper (k : Nat) where
  head : Time k
  tail : List (Time k)

namespace Upper
open Time (dominated eval_le_of_dominated)

def single (f : Time k) : Upper k := ⟨f, []⟩

private def forms (u : Upper k) : List (Time k) := u.head :: u.tail

private def evalList (fs : List (Time k)) (c : Nat) (xs : Vector Word k) : Nat :=
  fs.foldr (fun f n => max (f.eval c xs) n) 0

def eval (u : Upper k) (c : Nat) (xs : Vector Word k) : Nat := evalList u.forms c xs

private theorem evalList_le (fs : List (Time k)) (c : Nat) (xs : Vector Word k) (n : Nat) :
    evalList fs c xs ≤ n ↔ ∀ f ∈ fs, f.eval c xs ≤ n := by
  induction fs with
  | nil => simp [evalList]
  | cons f fs ih =>
    change max (f.eval c xs) (evalList fs c xs) ≤ n ↔ _
    rw [Nat.max_le, ih]
    simp

private theorem eval_le (u : Upper k) (c : Nat) (xs : Vector Word k) (n : Nat) :
    u.eval c xs ≤ n ↔ ∀ f ∈ u.forms, f.eval c xs ≤ n :=
  evalList_le _ _ _ _

private theorem le_eval {u : Upper k} {f : Time k} (h : f ∈ u.forms) (c : Nat)
    (xs : Vector Word k) : f.eval c xs ≤ u.eval c xs :=
  (eval_le u c xs _).mp (Nat.le_refl _) f h

theorem monoWords {xs ys : Vector Word k} (u : Upper k) (c : Nat) (h : WordsLE xs ys) :
    u.eval c xs ≤ u.eval c ys := by
  apply (eval_le _ _ _ _).mpr
  intro f hf
  exact Nat.le_trans (f.monoWords c h) (le_eval hf c ys)

@[simp] theorem eval_single (f : Time k) (c : Nat) (xs : Vector Word k) :
    (single f).eval c xs = f.eval c xs := by
  simp [eval, forms, evalList, single]

/-- Skip an already dominated form, or remove the forms it dominates. -/
private def insert (f : Time k) (u : Upper k) : Upper k :=
  if u.forms.any (dominated f) then u
  else ⟨f, u.forms.filter (fun g => !dominated g f)⟩

private theorem eval_insert (f : Time k) (u : Upper k) (c : Nat) (xs : Vector Word k) :
    (insert f u).eval c xs = max (f.eval c xs) (u.eval c xs) := by
  unfold insert
  split
  next h =>
    obtain ⟨g, hg, hfg⟩ := List.any_eq_true.mp h
    exact (Nat.max_eq_right (Nat.le_trans (eval_le_of_dominated hfg c xs)
      (le_eval hg c xs))).symm
  next =>
    apply Nat.le_antisymm
    · apply (eval_le _ c xs _).mpr
      intro g hg
      rw [forms, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_eval (List.mem_filter.mp hg).1 c xs) (Nat.le_max_right _ _)
    · apply Nat.max_le.mpr
      constructor
      · exact le_eval (by simp [forms]) c xs
      · apply (eval_le _ c xs _).mpr
        intro g hg
        by_cases h : dominated g f = true
        · exact Nat.le_trans (eval_le_of_dominated h c xs) (le_eval (by simp [forms]) c xs)
        · have kept : g ∈ u.forms.filter (fun g => !dominated g f) := by
            exact List.mem_filter.mpr ⟨hg, by simp [h]⟩
          exact le_eval (List.mem_cons_of_mem _ kept) c xs

private theorem eval_foldr_insert (fs : List (Time k)) (b : Upper k) (c : Nat)
    (xs : Vector Word k) :
    (fs.foldr insert b).eval c xs = max (evalList fs c xs) (b.eval c xs) := by
  induction fs with
  | nil => simp [evalList]
  | cons f fs ih =>
    change (insert f (fs.foldr insert b)).eval c xs =
      max (max (f.eval c xs) (evalList fs c xs)) (b.eval c xs)
    rw [eval_insert, ih, Nat.max_assoc]

def join (a b : Upper k) : Upper k := a.forms.foldr insert (b.tail.foldr insert (single b.head))

@[simp] theorem eval_join (a b : Upper k) (c : Nat) (xs : Vector Word k) :
    (a.join b).eval c xs = max (a.eval c xs) (b.eval c xs) := by
  rw [join, eval_foldr_insert, eval_foldr_insert, eval_single]
  change max (a.eval c xs) (max (evalList b.tail c xs) (b.head.eval c xs)) =
    max (a.eval c xs) (max (b.head.eval c xs) (evalList b.tail c xs))
  rw [Nat.max_comm (evalList b.tail c xs)]

private def map (f : Time j → Time k) (u : Upper j) : Upper k :=
  ⟨f u.head, u.tail.map f⟩

/-- Substitute the successor capacity and add the preceding contribution. -/
def follow (u : Upper k) (offset : Time k) (growth : Form k) : Upper k :=
  u.map (fun f => offset.add (f.after growth))

@[simp] theorem eval_follow (u : Upper k) (offset : Time k) (growth : Form k) (c : Nat)
    (xs : Vector Word k) :
    (u.follow offset growth).eval c xs = offset.eval c xs + u.eval (c + growth.eval c xs) xs := by
  obtain ⟨f, fs⟩ := u
  simp only [follow, map, eval, forms]
  change max ((offset.add (f.after growth)).eval c xs) (evalList _ c xs) = _
  induction fs generalizing f with
  | nil => simp [evalList]
  | cons g gs ih =>
    change max ((offset.add (f.after growth)).eval c xs)
      (max ((offset.add (g.after growth)).eval c xs) (evalList _ c xs)) =
      offset.eval c xs + max (f.eval _ xs) (max (g.eval _ xs) (evalList gs _ xs))
    rw [ih g, Time.eval_add, Time.eval_after, Nat.add_max_add_left]
    rfl

def pass (u : Upper j) (args : Vector (Operand k) j) : Upper k :=
  u.map (fun f => f.pass args)

@[simp] theorem eval_pass (u : Upper j) (args : Vector (Operand k) j) (c : Nat)
    (xs : Vector Word k) : (u.pass args).eval c xs = u.eval c (args.map (Operand.read xs)) := by
  change evalList (u.forms.map (fun f => f.pass args)) c xs =
    evalList u.forms c (args.map (Operand.read xs))
  generalize u.forms = fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, evalList, List.foldr_cons, Time.eval_pass]
    exact congrArg (max _) ih

theorem mono (u : Upper k) (xs : Vector Word k) (h : c ≤ d) : u.eval c xs ≤ u.eval d xs :=
  (eval_le _ _ _ _).mpr fun f hf => Nat.le_trans (f.mono xs h) (le_eval hf d xs)

def width (u : Upper k) : Nat := u.forms.length

def collapse (u : Upper k) : Time k := u.tail.foldr Time.join u.head

theorem le_collapse (u : Upper k) (c : Nat) (xs : Vector Word k) :
    u.eval c xs ≤ u.collapse.eval c xs := by
  obtain ⟨f, fs⟩ := u
  induction fs generalizing f with
  | nil => simp [collapse, eval, forms, evalList]
  | cons g gs ih =>
    change max (f.eval c xs) (max (g.eval c xs) (evalList gs c xs)) ≤
      (g.join (gs.foldr Time.join f)).eval c xs
    have bound := Time.eval_join g (gs.foldr Time.join f) c xs
    have tailBound := ih f
    change max (f.eval c xs) (evalList gs c xs) ≤ (gs.foldr Time.join f).eval c xs at tailBound
    omega

def pretty (u : Upper k) (names : List String) : String :=
  match u.tail with
  | [] => u.head.pretty names
  | _ :: _ => "max(" ++ String.intercalate ", " (u.forms.map (fun f => f.pretty names)) ++ ")"

/-- Certify that every alternative is dominated coefficient by coefficient. -/
def check (u : Upper k) (cap : Time k) :
    Option (PLift (∀ c xs, u.eval c xs ≤ cap.eval c xs)) :=
  if h : u.forms.all (fun f => dominated f cap) then
    some ⟨fun c xs => (eval_le u c xs _).mpr fun f hf =>
      eval_le_of_dominated (List.all_eq_true.mp h f hf) c xs⟩
  else none

/-- Report the first alternative whose coefficients exceed the cap. -/
def failure (u : Upper k) (cap : Time k) (names : List String) : String :=
  match u.forms.find? (fun f => !dominated f cap) with
  | some f => s!"cannot prove {f.pretty names} ≤ {cap.pretty names} by coefficient comparison"
  | none => s!"all alternatives are bounded by {cap.pretty names}"

end Upper
end V.Linear
