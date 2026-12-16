import V.Post.Path
import V.Store
import V.Interval

/-!
# Finite alternatives for input and output kinds

Use the same enumeration for exact input references and for summaries
restricted to a provider's public guarantees. Check the size of each
Cartesian product before allocating any of its pairs.
-/
namespace V.Fact
open Static (Kind)

namespace Post

def pairs (xs ys : List Mark) : List Mark :=
  if xs.length * ys.length ≤ 128 then
    xs.flatMap fun x => ys.map (Mark.pair x)
  else [.unknown]

theorem pairs_sound {xs ys : List Mark} {root x y : Tree} {a b : Mark}
    (ha : a ∈ xs) (hb : b ∈ ys) (hx : Holds root a x) (hy : Holds root b y) :
    ∃ m ∈ pairs xs ys, Holds root m (.pair x y) := by
  unfold pairs
  split
  · exact ⟨.pair a b, List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩, hx,hy⟩
  · exact ⟨.unknown, by simp, trivial⟩

private def bufferLeaves (leaf : Path → Mark) (p : Path) :=
  Mark.pair (leaf (p ++ [.fst])) (leaf (p ++ [.snd]))

private theorem bufferLeaves_sound (leaf : Path → Mark) (root source : Tree)
    (ok : ∀ p n, locate source p = some (.atom n) → Holds root (leaf p) (.atom n))
    (b : Buffer) (p : Path) (here : locate source p = some (Static.bufferSize.view b)) :
    Holds root (bufferLeaves leaf p) (Static.bufferSize.view b) :=
  ⟨ok _ _ (by rw [locate_append, here]; rfl), ok _ _ (by rw [locate_append, here]; rfl)⟩

def shapes (leaf : Path → Mark) : Kind → Path → List Mark
  | .pair a b, p =>
    pairs (shapes leaf a (p ++ [.fst])) (shapes leaf b (p ++ [.snd]))
  | .sum a b, p =>
    cap ((shapes leaf a (p ++ [.inl])).map .inl ++ (shapes leaf b (p ++ [.inr])).map .inr)
  | .sealed _ k, p => shapes leaf k p
  | .buffer, p => [bufferLeaves leaf p]
  | .pending, p => [.pair (leaf (p ++ [.fst])) (bufferLeaves leaf (p ++ [.snd]))]
  | _, p => [leaf p]

theorem shapes_sound (leaf : Path → Mark) (root source : Tree)
    (leaf_ok : ∀ p n, locate source p = some (.atom n) → Holds root (leaf p) (.atom n))
    (k : Kind) (x : k.denote) (p : Path) (here : locate source p = some (k.measure.view x)) :
    ∃ out ∈ shapes leaf k p, Holds root out (k.measure.view x) := by
  induction k generalizing p with
  | pair a b left right =>
    obtain ⟨ma, ha, va⟩ := left x.1 (p ++ [.fst]) (by simp [locate_append, here, Kind.measure, Static.pair, locate])
    obtain ⟨mb, hb, vb⟩ := right x.2 (p ++ [.snd]) (by simp [locate_append, here, Kind.measure, Static.pair, locate])
    exact pairs_sound ha hb va vb
  | sum a b left right =>
    cases x with
    | inl x =>
      obtain ⟨m, h, ok⟩ := left x (p ++ [.inl]) (by simp [locate_append, here, Kind.measure, Static.sum, locate])
      exact mem_cap (m := .inl m) (List.mem_append_left _ (List.mem_map.mpr ⟨m,h,rfl⟩)) ok
    | inr x =>
      obtain ⟨m, h, ok⟩ := right x (p ++ [.inr]) (by simp [locate_append, here, Kind.measure, Static.sum, locate])
      exact mem_cap (m := .inr m) (List.mem_append_right _ (List.mem_map.mpr ⟨m,h,rfl⟩)) ok
  | sealed _ _ ih => exact ih x p here
  | buffer => exact ⟨_, List.mem_singleton_self _, bufferLeaves_sound leaf root source leaf_ok x p here⟩
  | pending =>
    have room := leaf_ok (p ++ [.fst]) x.width (by rw [locate_append, here]; rfl)
    have buf := bufferLeaves_sound leaf root source leaf_ok x.buf (p ++ [.snd])
      (by rw [locate_append, here]; rfl)
    exact ⟨_, List.mem_singleton_self _, room, buf⟩
  | _ => exact ⟨leaf p, by simp [shapes], leaf_ok p _ here⟩

/-- Apply the same interval refinements as an observed branch. Keep
the exact entry reference on both sides of the interval. -/
def seedLeaf (g : Option Guard) (p : Path) : Mark :=
  let m := Mark.known (.ref p)
  match g with
  | none => m
  | some a =>
    if a.path = p then
      match a.direction with
      | .lower => Static.Transfer.atLeast m a.threshold
      | .upper => Static.Transfer.atMost m a.threshold
    else m

theorem seedLeaf_sound {g : Option Guard} {x : Tree} (met : Guard.Met g x)
    (p : Path) (n : Nat) (here : locate x p = some (.atom n)) :
    Holds x (seedLeaf g p) (.atom n) := by
  have obs : Holds x (.known (.ref p)) (.atom n) :=
    known_ok (by simp [Term.eval, locate_get here, Tree.get])
  cases g with
  | none => exact obs
  | some a =>
    simp only [seedLeaf]
    split
    · rename_i eq
      cases e : a.direction <;>
        simp [Guard.Met, eq, e, Direction.holds, locate_get here, Tree.get] at met
      · exact Static.Transfer.atLeast_ok obs met
      · exact Static.Transfer.atMost_ok obs met
    · exact obs

end Post

def seeds (i : Kind) (g : Option Guard := none) : List Mark :=
  Post.shapes (Post.seedLeaf g) i []

theorem guarded_seeds_sound (i : Kind) (x : i.denote) {g : Option Guard}
    (met : Guard.Met g (i.measure.view x)) :
    ∃ m ∈ seeds i g, Holds (i.measure.view x) m (i.measure.view x) :=
  Post.shapes_sound _ _ _ (Post.seedLeaf_sound met) i x [] (by simp [locate])

theorem seeds_sound (i : Kind) (x : i.denote) :
    ∃ m ∈ seeds i, Holds (i.measure.view x) m (i.measure.view x) :=
  guarded_seeds_sound i x (g := none) trivial

/-- Analyze each distinct guard once. Stop on the first entry and outcome
where a clause with that guard cannot be established. -/
def failure (i : Kind) (flow : Flow) (cs : List Clause) : Option Clause :=
  (cs.map Clause.guard).eraseDups.findSome? fun g =>
    let group := cs.filter fun c => decide (c.guard = g)
    (seeds i g).findSome? fun m =>
      (flow m).findSome? fun out => group.find? fun c => !Post.proves out c

def check (i : Kind) (flow : Flow) (cs : List Clause) : Bool :=
  (failure i flow cs).isNone

theorem check_sound {i : Kind} {f : Flow} {cs : List Clause} (ok : check i f cs = true)
    (x : i.denote) (y : Tree) (step : Describes f (i.measure.view x) y) :
    Satisfies cs (i.measure.view x) y := by
  intro c hc met
  obtain ⟨m, hm, seed⟩ := guarded_seeds_sound i x met
  obtain ⟨out, hout, holds⟩ := step _ m seed
  have guardMem : c.guard ∈ (cs.map Clause.guard).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem hc)
  simp only [check, Option.isNone_iff_eq_none, failure, List.findSome?_eq_none_iff,
    List.find?_eq_none] at ok
  have yes := ok c.guard guardMem m hm out hout c (List.mem_filter.mpr ⟨hc, by simp⟩)
  exact Post.proves_sound holds (by simpa using yes)

end V.Fact
