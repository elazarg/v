import V.Post.Shape

/-!
# Publishing owner postconditions

The exported flow depends only on the output kind and declared clauses.
For each output leaf, substitute the caller's knowledge of the inputs into
the declared bounds. Retain every alternative consistent with the
declared exit tags. No implementation flow is needed by a caller.
-/
namespace V.Fact
open Static (Kind)

namespace Post

/-- A conditional promise is available only where the caller can prove
its entry threshold from the argument it is actually supplying. -/
def active (input : Mark) (c : Clause) : Bool :=
  match c.guard with
  | none => true
  | some g =>
    let r := inspect input g.path
    match g.direction with
    | .lower => (Amount.lit g.threshold).le (lower r)
    | .upper => (uppers r).any (·.le (.lit g.threshold))

theorem active_sound {root x : Tree} {m : Mark} {c : Clause}
    (ok : Holds root m x) (yes : active m c = true) : Guard.Met c.guard x := by
  unfold active at yes
  cases h : c.guard with
  | none => trivial
  | some g =>
    cases e : g.direction <;> simp only [Guard.Met, h, e, Direction.holds] at yes ⊢
    · exact Nat.le_trans (Amount.le_sound yes root) (lower_sound ok g.path)
    · obtain ⟨u,mem,le⟩ := List.any_eq_true.mp yes
      exact Nat.le_trans (upper_sound ok g.path mem) (Term.le_sound le root)

/-- Substitution composes the declared shift with the caller's lower bound.
The result keeps at most one residual per input observation. -/
def resolve (input : Mark) : Term → Amount
  | .lit n => .lit n
  | .ref p take give => (lower (inspect input p)).shift take give

theorem resolve_sound {root x : Tree} {m : Mark} (ok : Holds root m x) (t : Term) :
    (resolve m t).eval root ≤ t.eval x := by
  cases t with
  | lit => exact Nat.le_refl _
  | ref p take give =>
    rw [resolve, Amount.eval_shift, Term.eval]
    exact Nat.add_le_add_right (Nat.sub_le_sub_right (lower_sound ok p) take) give

/-- Combine the guarantees on each output leaf after rebasing them onto
the caller's input. The result keeps the floor and all independent references. -/
def amount (input : Mark) (p : Path) : List Clause → Amount
  | [] => .lit 0
  | c :: cs =>
    let rest := amount input p cs
    match c.bound with
    | .lower t => if c.path = p then rest.join (resolve input t) else rest
    | _ => rest

theorem amount_sound {root x y : Tree} {m : Mark} {cs : List Clause} (ok : Holds root m x)
    (sat : ∀ c ∈ cs, c.Guarantee x y) (p : Path) (n : Nat) (here : locate y p = some (.atom n)) :
    (amount m p cs).eval root ≤ n := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have rest := ih (fun d hd => sat d (List.mem_cons_of_mem _ hd))
    cases hc : c.bound with
    | tag | upper => simpa only [amount,hc] using rest
    | lower t =>
      simp only [amount,hc]
      split
      · rename_i yes
        have assertion := sat c List.mem_cons_self
        simp [Clause.Guarantee, hc, yes, here, locate_get here, Tree.get] at assertion
        rw [Amount.eval_join]
        exact Nat.max_le.mpr ⟨rest, Nat.le_trans (resolve_sound ok t) assertion⟩
      · exact rest

/-- Each known upper bound remains valid after the same monotone shift.
An unbounded input supplies no upper bound, even after subtraction. -/
def resolveUpper (input : Mark) : Term → List Term
  | .lit n => [.lit n]
  | .ref p take give => (uppers (inspect input p)).map (·.shift take give)

theorem resolveUpper_sound {root x : Tree} {m : Mark} (ok : Holds root m x) (t : Term)
    {u : Term} (mem : u ∈ resolveUpper m t) : t.eval x ≤ u.eval root := by
  cases t with
  | lit n =>
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.le_refl _
  | ref p take give =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
    rw [Term.eval_shift, Term.eval]
    exact Nat.add_le_add_right (Nat.sub_le_sub_right (upper_sound ok p hs) take) give

private def ceilings (p : Path) (cs : List Clause) : List Term :=
  cs.filterMap fun c =>
    match c.bound with
    | .upper t => if c.path = p then some t else none
    | _ => none

/-- Discard implied declarations before expanding the caller's observations.
Subtraction may collapse distinct observations into the same bound. -/
def upperCandidates (input : Mark) (ts : List Term) : List Term :=
  (Upper.cap ts).flatMap fun t => Upper.cap (resolveUpper input t)

theorem length_upperCandidates (input : Mark) (ts : List Term) :
    (upperCandidates input ts).length ≤ Upper.limit * Upper.limit := by
  have bound (xs : List Term) :
      (xs.flatMap fun t => Upper.cap (resolveUpper input t)).length ≤ xs.length * Upper.limit := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := Upper.length_cap (resolveUpper input x)
      omega
  exact Nat.le_trans (bound _) (Nat.mul_le_mul_right _ (Upper.length_cap ts))

/-- Different declared inputs can refer to the same caller observation. -/
def upperBounds (input : Mark) (p : Path) (cs : List Clause) : List Term :=
  Upper.cap (upperCandidates input (ceilings p cs))

theorem upperBounds_sound {root x y : Tree} {m : Mark} {cs : List Clause} (ok : Holds root m x)
    (sat : ∀ c ∈ cs, c.Guarantee x y) (p : Path) (n : Nat) (here : locate y p = some (.atom n)) :
    ∀ u ∈ upperBounds m p cs, n ≤ u.eval root := by
  intro u hu
  obtain ⟨t, ht, mem⟩ := List.mem_flatMap.mp (Upper.mem_cap hu)
  obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp (Upper.mem_cap ht)
  cases h : c.bound with
  | tag | lower => simp [h] at eq
  | upper v =>
    simp [h] at eq
    obtain ⟨yes, rfl⟩ := eq
    have assertion := sat c hc
    simp [Clause.Guarantee, h, yes, here, locate_get here, Tree.get] at assertion
    exact Nat.le_trans assertion (resolveUpper_sound ok _ (Upper.mem_cap mem))

def leaf (input : Mark) (cs : List Clause) (p : Path) : Mark :=
  .atom (amount input p cs) (upperBounds input p cs)

def compatible (out : Mark) (c : Clause) : Bool :=
  match c.bound with
  | .tag => !absent (inspect out c.path)
  | _ => true

theorem compatible_sound {x y root : Tree} {out : Mark} {c : Clause}
    (ok : Holds root out y) (sat : c.Guarantee x y) : compatible out c = true := by
  simp only [compatible, Clause.Guarantee] at *
  cases hc : c.bound with
  | lower | upper => rfl
  | tag =>
    rw [hc] at sat
    simp [not_absent ok sat]

end Post

def publish (k : Kind) (cs : List Clause) : Flow := fun input =>
  let cs := cs.filter (Post.active input)
  (Post.shapes (Post.leaf input cs) k []).filter fun out => cs.all (Post.compatible out)

theorem publish_sound {k : Kind} {cs : List Clause} (x : Tree) (y : k.denote)
    (ok : Satisfies cs x (k.measure.view y)) :
    Describes (publish k cs) x (k.measure.view y) := by
  intro root m known
  let facts := cs.filter (Post.active m)
  have sat : ∀ c ∈ facts, c.Guarantee x (k.measure.view y) := by
    intro c hc
    obtain ⟨member, yes⟩ := List.mem_filter.mp hc
    exact ok c member (Post.active_sound known yes)
  let leaf := Post.leaf m facts
  have good : ∀ p n, locate (k.measure.view y) p = some (.atom n) →
      Holds root (leaf p) (.atom n) := by
    intro p n here
    exact ⟨Post.amount_sound known sat p n here, Post.upperBounds_sound known sat p n here⟩
  obtain ⟨out,mem,holds⟩ :=
    Post.shapes_sound leaf root _ good k y [] (by simp [locate])
  exact ⟨out, List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr fun c hc =>
    Post.compatible_sound holds (sat c hc)⟩, holds⟩

end V.Fact
