import V.Post.Shape

/-!
# Publishing owner postconditions

The exported flow depends only on the output kind and declared clauses.
For each output leaf, substitute the caller's knowledge of the inputs into
the declared bounds. Eliminate alternatives ruled out by exit tags or
contradictory bounds. No implementation flow is needed by a caller.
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

/-- Equality of initialized words also transports the exact length. The
converse would be unsound even when capacity is preserved as well. -/
private def termAt (dir : Direction) (p : Path) (c : Clause) : Option Term :=
  if c.path = p then
    match c.bound, dir with
    | .contents src, _ => some (.ref src)
    | .lower t, .lower | .upper t, .upper => some t
    | _, _ => none
  else none

private theorem termAt_sound {dir : Direction} {p : Path} {c : Clause} {x y v : Tree} {t : Term}
    (ok : c.Guarantee x y) (here : locate y p = some v) (yes : termAt dir p c = some t) :
    dir.holds (t.eval x) (v.get []) := by
  unfold termAt at yes
  split at yes
  · rename_i eq
    simp only [Clause.Guarantee, eq] at ok
    cases h : c.bound <;> rw [h] at ok yes <;> cases dir <;>
      simp [here, locate_get here, Direction.holds] at ok yes ⊢ <;> try contradiction
    all_goals subst t
    all_goals first | exact ok | simp [Term.eval, locate_get ok]
  · contradiction

/-- Combine the guarantees on each output leaf after rebasing them onto
the caller's input. The result keeps the floor and all independent references. -/
def amount (input : Mark) (p : Path) : List Clause → Amount
  | [] => .lit 0
  | c :: cs =>
    let rest := amount input p cs
    match termAt .lower p c with
    | some t => rest.join (resolve input t)
    | none => rest

theorem amount_sound {root x y : Tree} {m : Mark} {cs : List Clause} (ok : Holds root m x)
    (sat : ∀ c ∈ cs, c.Guarantee x y) (p : Path) (v : Tree) (here : locate y p = some v) :
    (amount m p cs).eval root ≤ v.get [] := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have rest := ih (fun d hd => sat d (List.mem_cons_of_mem _ hd))
    simp only [amount]
    split
    · rename_i t yes
      rw [Amount.eval_join]
      exact Nat.max_le.mpr ⟨rest, Nat.le_trans (resolve_sound ok t)
        (termAt_sound (sat c List.mem_cons_self) here yes)⟩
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
  cs.filterMap (termAt .upper p)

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
    (sat : ∀ c ∈ cs, c.Guarantee x y) (p : Path) (v : Tree) (here : locate y p = some v) :
    ∀ u ∈ upperBounds m p cs, v.get [] ≤ u.eval root := by
  intro u hu
  obtain ⟨t, ht, mem⟩ := List.mem_flatMap.mp (Upper.mem_cap hu)
  obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp (Upper.mem_cap ht)
  exact Nat.le_trans (termAt_sound (sat c hc) here eq) (resolveUpper_sound ok _ (Upper.mem_cap mem))

/-- Rebase the public sequence equality onto the caller's original input.
A result that only promises the right length has no known origin. -/
def rebase (input : Mark) (p : Path) : List Clause → Option Path
  | [] => none
  | c :: cs =>
    match c.bound with
    | .contents q => if c.path = p then origin (inspect input q) else rebase input p cs
    | _ => rebase input p cs

theorem rebase_sound {root x y : Tree} {m : Mark} {cs : List Clause} (ok : Holds root m x)
    (sat : ∀ c ∈ cs, c.Guarantee x y) (p : Path) (xs) (here : locate y p = some (.words xs)) :
    Tracks root (rebase m p cs) xs := by
  induction cs with
  | nil => exact untracked _ _
  | cons c cs ih =>
    have rest := ih (fun d hd => sat d (List.mem_cons_of_mem _ hd))
    simp only [rebase]
    split
    · rename_i q h
      split
      · rename_i yes
        have assertion := sat c List.mem_cons_self
        simp only [Clause.Guarantee, h, yes] at assertion
        intro r known
        obtain ⟨data, hx, orig⟩ := origin_sound ok known
        exact orig.trans (hx.symm.trans (assertion _ here))
      · exact rest
    · exact rest

def leaf (input : Mark) (cs : List Clause) : Leaves :=
  ⟨fun p => .atom (amount input p cs) (upperBounds input p cs), fun p => rebase input p cs⟩

/-- A reached leaf cannot have an upper bound strictly below its lower
bound for every root. Compare the successor so equal bounds, crossing
symbolic bounds and unknown subtrees all remain possible. -/
def possible : Mark → Bool
  | .unknown => true
  | .atom lo us => us.all fun u => !(u.amount.shift 0 1).le lo
  | .words m _ | .inl m | .inr m => possible m
  | .pair a b => possible a && possible b

theorem possible_sound {root x : Tree} {m : Mark} (ok : Holds root m x) :
    possible m = true := by
  induction m generalizing x with
  | unknown => rfl
  | atom lo us =>
    cases x <;> simp only [Holds] at ok <;> try contradiction
    apply List.all_eq_true.mpr
    intro u mem
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro yes
    have lt := Amount.le_sound yes root
    rw [Amount.eval_shift, Term.eval_amount, Nat.sub_zero] at lt
    exact Nat.not_succ_le_self _ (Nat.le_trans lt (Nat.le_trans ok.1 (ok.2 u mem)))
  | words _ _ ih =>
    cases x <;> simp only [Holds] at ok <;> try contradiction
    exact ih ok.1
  | inl _ ih | inr _ ih =>
    cases x <;> simp only [Holds] at ok <;> try contradiction
    exact ih ok
  | pair _ _ left right =>
    cases x <;> simp only [Holds] at ok <;> try contradiction
    exact Bool.and_eq_true_iff.mpr ⟨left ok.1, right ok.2⟩

def compatible (out : Mark) (c : Clause) : Bool :=
  match c.bound with
  | .tag => !absent (inspect out c.path)
  | _ => true

theorem compatible_sound {x y root : Tree} {out : Mark} {c : Clause}
    (ok : Holds root out y) (sat : c.Guarantee x y) : compatible out c = true := by
  simp only [compatible, Clause.Guarantee] at *
  cases hc : c.bound with
  | lower | upper | contents => rfl
  | tag =>
    rw [hc] at sat
    simp [not_absent ok sat]

end Post

def publish (k : Kind) (cs : List Clause) : Flow := fun input =>
  let cs := cs.filter (Post.active input)
  (Post.shapes (Post.leaf input cs) k []).filter fun out =>
    cs.all (Post.compatible out) && Post.possible out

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
  have good : leaf.Sound root (k.measure.view y) :=
    ⟨fun p v here => ⟨Post.amount_sound known sat p v here, Post.upperBounds_sound known sat p v here⟩,
     Post.rebase_sound known sat⟩
  obtain ⟨out,mem,holds⟩ :=
    Post.shapes_sound leaf root _ good k y [] (by simp [locate])
  have tags := List.all_eq_true.mpr (fun c hc => Post.compatible_sound holds (sat c hc))
  exact ⟨out, List.mem_filter.mpr ⟨mem, Bool.and_eq_true_iff.mpr
    ⟨tags, Post.possible_sound holds⟩⟩, holds⟩

end V.Fact
