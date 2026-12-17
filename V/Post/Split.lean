import V.Post

/-!
# Checking postconditions at saturation boundaries

An exit may only be reachable when a subtraction does not saturate.
If an upper bound misses its target by a constant floor, analyze the
entry on either side of the point where the target reaches that floor.
Both sides have to prove the original clause using the same public flow.
-/
namespace V.Fact
open Static (Kind)
namespace Post

/-- A lower bound on the input gives a lower bound on the target of
an upper assertion. This matters on the high side of a split. -/
private def provesUnder (seed out : Mark) (c : Clause) : Bool :=
  proves out c || match c.bound with
  | .upper t => (uppers (inspect out c.path)).any fun u => u.amount.le (resolve seed t)
  | _ => false

private theorem provesUnder_sound {x y : Tree} {seed out : Mark} {c : Clause}
    (entry : Holds x seed x) (result : Holds x out y) (yes : provesUnder seed out c = true) :
    c.Guarantee x y := by
  simp only [provesUnder, Bool.or_eq_true] at yes
  rcases yes with direct | contextual
  · exact proves_sound result direct
  cases h : c.bound <;> simp only [h, Bool.false_eq_true] at contextual
  obtain ⟨u,mem,le⟩ := List.any_eq_true.mp contextual
  simp only [Clause.Guarantee, h]
  intro _
  have hi := upper_sound result _ mem
  rw [← Term.eval_amount] at hi
  exact Nat.le_trans hi (Nat.le_trans (Amount.le_sound le x) (resolve_sound entry _))

/-- For a target (x - a) + b and candidate floor b + d, the first
possible crossing is x = a + d. On the high side the target equals
(x - (a + d)) + (b + d). Use the least crossing that would suffice for
some available upper bound. This only selects a cut, never a proof. -/
private def crossing (out : Mark) (c : Clause) : Option (Path × Nat) :=
  match c.bound with
  | .upper (.ref p a b) =>
    let cuts := (uppers (inspect out c.path)).filterMap fun u =>
      let d := u.amount.floor - b
      if 0 < d && u.le (.ref p (a+d) (b+d)) then some (a+d) else none
    cuts.min?.map fun n => (p,n)
  | _ => none

private def under (i : Kind) (f : Flow) (c : Clause) (g : Guard) : Bool :=
  (seeds i (some g)).all fun m => (f m).all fun out => provesUnder m out c

private theorem under_sound {i : Kind} {f : Flow} {c : Clause} {g : Guard}
    {x : i.denote} {y : Tree} (step : Describes f (i.measure.view x) y)
    (yes : under i f c g = true) (met : Guard.Met (some g) (i.measure.view x)) :
    c.Guarantee (i.measure.view x) y := by
  obtain ⟨m, hm, seed⟩ := guarded_seeds_sound i x met
  obtain ⟨out, hout, holds⟩ := step _ m seed
  exact provesUnder_sound seed holds (List.all_eq_true.mp (List.all_eq_true.mp yes m hm) out hout)

private def splitAt (i : Kind) (f : Flow) (c : Clause) (out : Mark) : Bool :=
  match crossing out c with
  | none => false
  | some (p,n) =>
    under i f c ⟨p,n-1,c.input,.upper⟩ && under i f c ⟨p,n,c.input,.lower⟩

private theorem splitAt_sound {i : Kind} {f : Flow} {c : Clause} {out : Mark}
    {x : i.denote} {y : Tree} (step : Describes f (i.measure.view x) y)
    (yes : splitAt i f c out = true) : c.Guarantee (i.measure.view x) y := by
  unfold splitAt at yes
  split at yes
  · contradiction
  · rename_i p n _
    simp only [Bool.and_eq_true] at yes
    obtain ⟨lo,hi⟩ := yes
    by_cases h : n ≤ (i.measure.view x).get p
    · exact under_sound step hi h
    · exact under_sound step lo (by simp only [Guard.Met, Direction.holds]; omega)

/-- Entry leaves always have an exact reference. An unknown entry subtree
therefore records a merge at the shape limit. Never expose private paths. -/
private def merged : Mark → Bool
  | .unknown => true
  | .pair a b => merged a || merged b
  | .inl a | .inr a => merged a
  | .atom .. | .words .. => false

/-- A failed proof carries an unresolved abstract observation. It is
insufficient evidence for the clause, not a concrete counterexample. -/
structure Gap where
  clause : Clause
  observation : Selection
  mergedInput : Bool

def Gap.explain (gap : Gap) : String :=
  let why := match numeric gap.observation, gap.clause.bound with
    | .opaquePath, _ | .here .unknown, _ => "the result path is unknown"
    | _, .contents _ =>
      if (origin gap.observation).isSome then "the sequence comes from a different input"
      else "no equality of initialized words is known on this exit"
    | _, .tag => "the analysis still allows another exit"
    | _, .lower _ => "the known lower bound is insufficient"
    | .here (.atom _ []), .upper _ => "no upper bound is available on this exit"
    | .here (.atom _ ts), .upper _ =>
      if ts.length == Upper.limit then
        s!"none of the {Upper.limit} retained upper bounds suffices"
      else "the known upper bounds are insufficient"
    | _, .upper _ => "the result amount is unknown"
  let note := if gap.mergedInput then "\n  input alternatives merged at the shape limit" else ""
  s!"cannot prove ensures {gap.clause.describe}\n  {why}{note}"

/-- Analyze a seed once for the whole group. A clause needing a split
is either rejected or proved for every input, so it leaves the group.
There are at most two extra analyses per clause, with no nested splits. -/
private def scan (i : Kind) (f : Flow) : List Mark → List Clause → Option Gap
  | [], _ => none
  | m :: ms, cs =>
    let outs := f m
    let gap := fun c => outs.find? fun out => !proves out c
    match cs.findSome? fun c => (gap c).bind fun out =>
      if splitAt i f c out then none else some (Gap.mk c (inspect out c.path) (merged m)) with
    | some g => some g
    | none => scan i f ms (cs.filter fun c => (gap c).isNone)

private theorem scan_sound {i : Kind} {f : Flow} {c : Clause} {cs : List Clause}
    {x : i.denote} {y : Tree} (step : Describes f (i.measure.view x) y)
    {ms : List Mark} {m : Mark} (seed : Holds (i.measure.view x) m (i.measure.view x))
    (hm : m ∈ ms) (hc : c ∈ cs) (ok : scan i f ms cs = none) :
    c.Guarantee (i.measure.view x) y := by
  induction ms generalizing cs with
  | nil => contradiction
  | cons a rest ih =>
    simp only [scan] at ok
    split at ok
    · contradiction
    · rename_i noneFailed
      cases miss : (f a).find? (fun out => !proves out c) with
      | some out =>
        have covered := List.findSome?_eq_none_iff.mp noneFailed c hc
        exact splitAt_sound (out := out) step (by simpa [miss, Option.bind_eq_bind] using covered)
      | none =>
        rcases List.mem_cons.mp hm with rfl | later
        · obtain ⟨out, hout, holds⟩ := step _ m seed
          exact proves_sound holds (by simpa using List.find?_eq_none.mp miss out hout)
        · exact ih later (List.mem_filter.mpr ⟨hc, by simp [miss]⟩) ok

end Post

/-- Share the initial analysis across all clauses with the same guard. -/
def failure (i : Kind) (flow : Flow) (cs : List Clause) : Option Post.Gap :=
  (cs.map Clause.guard).eraseDups.findSome? fun g =>
    Post.scan i flow (seeds i g) (cs.filter fun c => decide (c.guard = g))

def check (i : Kind) (flow : Flow) (cs : List Clause) : Bool :=
  (failure i flow cs).isNone

theorem check_sound {i : Kind} {f : Flow} {cs : List Clause} (ok : check i f cs = true)
    (x : i.denote) (y : Tree) (step : Describes f (i.measure.view x) y) :
    Satisfies cs (i.measure.view x) y := by
  intro c hc met
  obtain ⟨m, hm, seed⟩ := guarded_seeds_sound i x met
  have guardMem : c.guard ∈ (cs.map Clause.guard).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem hc)
  simp only [check, Option.isNone_iff_eq_none, failure, List.findSome?_eq_none_iff] at ok
  exact Post.scan_sound step seed hm (List.mem_filter.mpr ⟨hc, by simp⟩) (ok c.guard guardMem)

end V.Fact
