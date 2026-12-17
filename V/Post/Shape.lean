import V.Post.Path
import V.Store
import V.Interval

/-!
# Finite alternatives for input and output kinds

Use the same enumeration for exact input references and for summaries
restricted to a provider's public guarantees. Compute the facts shared
by all alternatives alongside the enumeration. A product that exceeds
the limit can retain these facts without building the Cartesian product.
-/
namespace V.Fact
open Static (Kind)

namespace Post

private structure Family where
  shared : Mark
  alternatives : List Mark

private def Family.one (m : Mark) : Family := ⟨m, [m]⟩

private def Family.product (a b : Family) : Family :=
  let both := Mark.pair a.shared b.shared
  if a.alternatives.length * b.alternatives.length ≤ 128 then
    ⟨both, a.alternatives.flatMap fun x => b.alternatives.map (Mark.pair x)⟩
  else .one both

/-- Neither tag is common to both arms. Its product siblings remain intact. -/
private def Family.choice (a b : Family) : Family :=
  ⟨.unknown, cap (a.alternatives.map .inl ++ b.alternatives.map .inr)⟩

private def Family.Covers (s : Family) (root x : Tree) : Prop :=
  Holds root s.shared x ∧ ∃ m ∈ s.alternatives, Holds root m x

private theorem Family.one_sound {m : Mark} {root x : Tree} (ok : Holds root m x) :
    (one m).Covers root x := ⟨ok, m, List.mem_singleton_self _, ok⟩

private theorem Family.product_sound {a b : Family} {root x y : Tree}
    (ha : a.Covers root x) (hb : b.Covers root y) :
    (a.product b).Covers root (.pair x y) := by
  have both : Holds root (.pair a.shared b.shared) (.pair x y) := ⟨ha.1, hb.1⟩
  unfold product
  dsimp only
  split
  · obtain ⟨u, hu, hx⟩ := ha.2
    obtain ⟨v, hv, hy⟩ := hb.2
    exact ⟨both, .pair u v, List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩, hx,hy⟩
  · exact one_sound both

/-- Both entry seeds and public summaries supply numeric facts at every
leaf and an optional input origin at each sequence leaf. -/
structure Leaves where
  number : Path → Mark
  origin : Path → Option Path

structure Leaves.Sound (leaf : Leaves) (root source : Tree) : Prop where
  number : ∀ p v, locate source p = some v → Holds root (leaf.number p) (.atom (v.get []))
  origin : ∀ p xs, locate source p = some (.words xs) → Tracks root (leaf.origin p) xs

private def bufferLeaves (leaf : Leaves) (p : Path) :=
  let data := p ++ [.snd]
  Mark.pair (leaf.number (p ++ [.fst])) (.words (leaf.number data) (leaf.origin data))

private theorem bufferLeaves_sound (leaf : Leaves) (root source : Tree)
    (ok : leaf.Sound root source)
    (b : Buffer) (p : Path) (here : locate source p = some (Static.bufferSize.view b)) :
    Holds root (bufferLeaves leaf p) (Static.bufferSize.view b) :=
  ⟨ok.number _ (.atom b.spare) (by rw [locate_append, here]; rfl),
    ok.number _ (.words b.data) (by rw [locate_append, here]; rfl),
    ok.origin _ _ (by rw [locate_append, here]; rfl)⟩

private def family (leaf : Leaves) : Kind → Path → Family
  | .pair a b, p =>
    .product (family leaf a (p ++ [.fst])) (family leaf b (p ++ [.snd]))
  | .sum a b, p =>
    .choice (family leaf a (p ++ [.inl])) (family leaf b (p ++ [.inr]))
  | .sealed _ k, p => family leaf k p
  | .buffer, p => .one (bufferLeaves leaf p)
  | .pending, p => .one (.pair (leaf.number (p ++ [.fst])) (bufferLeaves leaf (p ++ [.snd])))
  | _, p => .one (leaf.number p)

private theorem family_sound (leaf : Leaves) (root source : Tree)
    (leaf_ok : leaf.Sound root source)
    (k : Kind) (x : k.denote) (p : Path) (here : locate source p = some (k.measure.view x)) :
    (family leaf k p).Covers root (k.measure.view x) := by
  induction k generalizing p with
  | pair a b left right =>
    exact Family.product_sound
      (left x.1 (p ++ [.fst]) (by simp [locate_append, here, Kind.measure, Static.pair, locate]))
      (right x.2 (p ++ [.snd]) (by simp [locate_append, here, Kind.measure, Static.pair, locate]))
  | sum a b left right =>
    refine ⟨trivial, ?_⟩
    cases x with
    | inl x =>
      obtain ⟨m, h, ok⟩ := (left x (p ++ [.inl]) (by simp [locate_append, here, Kind.measure, Static.sum, locate])).2
      exact mem_cap (m := .inl m) (List.mem_append_left _ (List.mem_map.mpr ⟨m,h,rfl⟩)) ok
    | inr x =>
      obtain ⟨m, h, ok⟩ := (right x (p ++ [.inr]) (by simp [locate_append, here, Kind.measure, Static.sum, locate])).2
      exact mem_cap (m := .inr m) (List.mem_append_right _ (List.mem_map.mpr ⟨m,h,rfl⟩)) ok
  | sealed _ _ ih => exact ih x p here
  | buffer => exact Family.one_sound (bufferLeaves_sound leaf root source leaf_ok x p here)
  | pending =>
    have room := leaf_ok.number (p ++ [.fst]) (.atom x.width) (by rw [locate_append, here]; rfl)
    have buf := bufferLeaves_sound leaf root source leaf_ok x.buf (p ++ [.snd])
      (by rw [locate_append, here]; rfl)
    exact Family.one_sound ⟨room, buf⟩
  | _ => exact Family.one_sound (leaf_ok.number p _ here)

def shapes (leaf : Leaves) (k : Kind) (p : Path) : List Mark :=
  (family leaf k p).alternatives

theorem shapes_sound (leaf : Leaves) (root source : Tree)
    (leaf_ok : leaf.Sound root source)
    (k : Kind) (x : k.denote) (p : Path) (here : locate source p = some (k.measure.view x)) :
    ∃ out ∈ shapes leaf k p, Holds root out (k.measure.view x) :=
  (family_sound leaf root source leaf_ok k x p here).2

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
    (p : Path) (v : Tree) (here : locate x p = some v) :
    Holds x (seedLeaf g p) (.atom (v.get [])) := by
  have obs : Holds x (.known (.ref p)) (.atom (v.get [])) :=
    known_ok (by simp [Term.eval, locate_get here])
  cases g with
  | none => exact obs
  | some a =>
    simp only [seedLeaf]
    split
    · rename_i eq
      cases e : a.direction <;>
        simp [Guard.Met, eq, e, Direction.holds, locate_get here] at met
      · exact Static.Transfer.atLeast_ok obs met
      · exact Static.Transfer.atMost_ok obs met
    · exact obs

end Post

def seeds (i : Kind) (g : Option Guard := none) : List Mark :=
  Post.shapes ⟨Post.seedLeaf g, some⟩ i []

theorem guarded_seeds_sound (i : Kind) (x : i.denote) {g : Option Guard}
    (met : Guard.Met g (i.measure.view x)) :
    ∃ m ∈ seeds i g, Holds (i.measure.view x) m (i.measure.view x) :=
  Post.shapes_sound ⟨Post.seedLeaf g, some⟩ _ _
    ⟨Post.seedLeaf_sound met, by
      intro p xs here q eq
      cases eq
      exact here⟩ i x [] (by simp [locate])

theorem seeds_sound (i : Kind) (x : i.denote) :
    ∃ m ∈ seeds i, Holds (i.measure.view x) m (i.measure.view x) :=
  guarded_seeds_sound i x (g := none) trivial

end V.Fact
