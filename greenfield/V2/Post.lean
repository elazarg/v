import V2.Post.Shape

/-!
# Publishing owner postconditions

The exported flow depends only on the output kind and declared clauses.
For each output leaf, substitute the caller's knowledge of the inputs into
the declared lower bounds. Retain every alternative consistent with the
declared exit tags. No implementation flow is needed by a caller.
-/
namespace V2.Fact
open Static (Kind)

namespace Post

/-- A conditional promise is available only where the caller can prove
its entry threshold from the argument it is actually supplying. -/
def active (input : Mark) (c : Clause) : Bool :=
  match c.guard with
  | none => true
  | some g => (Term.lit g.minimum).le (lower (inspect input g.path))

theorem active_sound {root x : Tree} {m : Mark} {c : Clause}
    (ok : Holds root m x) (yes : active m c = true) : Guard.Met c.guard x := by
  unfold active at yes
  cases h : c.guard with
  | none => trivial
  | some g =>
    rw [h] at yes
    exact Nat.le_trans (Term.le_sound yes root) (lower_sound ok g.path)


def resolve (input : Mark) : Term → Term
  | .lit n => .lit n
  | .ref p => lower (inspect input p)

theorem resolve_sound {root x : Tree} {m : Mark} (ok : Holds root m x) (t : Term) :
    (resolve m t).eval root ≤ t.eval x := by
  cases t with
  | lit => exact Nat.le_refl _
  | ref p => exact lower_sound ok p

/-- Each leaf has room for one symbolic amount. Prefer the stronger one
when two declarations on the same leaf have comparable lower bounds. -/
def amount (input : Mark) (p : Path) : List Clause → Term
  | [] => .lit 0
  | c :: cs =>
    let rest := amount input p cs
    match c.bound with
    | none => rest
    | some t => if c.path = p && rest.le (resolve input t) then resolve input t else rest

theorem amount_sound {root x y : Tree} {m : Mark} {cs : List Clause} (ok : Holds root m x)
    (sat : ∀ c ∈ cs, c.Guarantee x y) (p : Path) (n : Nat) (here : locate y p = some (.atom n)) :
    (amount m p cs).eval root ≤ n := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have rest := ih (fun d hd => sat d (List.mem_cons_of_mem _ hd))
    cases hc : c.bound with
    | none => simpa only [amount,hc] using rest
    | some t =>
      simp only [amount,hc]
      split
      · rename_i yes
        simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
        have assertion := sat c List.mem_cons_self
        simp [Clause.Guarantee, hc, yes.1, here, locate_get here, Tree.get] at assertion
        exact Nat.le_trans (resolve_sound ok t) assertion
      · exact rest

def compatible (out : Mark) (c : Clause) : Bool :=
  match c.bound with
  | some _ => true
  | none => !absent (inspect out c.path)

theorem compatible_sound {x y root : Tree} {out : Mark} {c : Clause}
    (ok : Holds root out y) (sat : c.Guarantee x y) : compatible out c = true := by
  simp only [compatible, Clause.Guarantee] at *
  cases hc : c.bound with
  | some => rfl
  | none =>
    rw [hc] at sat
    simp [not_absent ok sat]

end Post

def publish (k : Kind) (cs : List Clause) : Flow := fun input =>
  let cs := cs.filter (Post.active input)
  let leaf := fun p => Mark.atom (Post.amount input p cs) false
  (Post.shapes leaf k []).filter fun out => cs.all (Post.compatible out)

theorem publish_sound {k : Kind} {cs : List Clause} (x : Tree) (y : k.denote)
    (ok : Satisfies cs x (k.measure.view y)) :
    Describes (publish k cs) x (k.measure.view y) := by
  intro root m known
  let facts := cs.filter (Post.active m)
  have sat : ∀ c ∈ facts, c.Guarantee x (k.measure.view y) := by
    intro c hc
    obtain ⟨member, yes⟩ := List.mem_filter.mp hc
    exact ok c member (Post.active_sound known yes)
  let leaf := fun p => Mark.atom (Post.amount m p facts) false
  have good : ∀ p n, locate (k.measure.view y) p = some (.atom n) →
      Holds root (leaf p) (.atom n) := by
    intro p n here
    exact ⟨Post.amount_sound known sat p n here, by simp⟩
  obtain ⟨out,mem,holds⟩ :=
    Post.shapes_sound leaf root _ good k y [] (by simp [locate])
  exact ⟨out, List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr fun c hc =>
    Post.compatible_sound holds (sat c hc)⟩, holds⟩

end V2.Fact
