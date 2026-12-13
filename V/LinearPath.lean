import V.Owned

namespace V.Linear
open Owned

/-- A leaf marks a buffer whose cells we track. Both leaf and stock give
    a lower bound on spare slots, but stock alone marks no cells.
    A hole may stand for an entire subtree. -/
inductive Tags where
  | hole
  | leaf (cells spare : Nat)
  | stock (spare : Nat)
  | tag (side : Bool) (payload : Tags)
  | pair (left right : Tags)
  deriving Inhabited

namespace Tags

inductive Fits : Tags → Tags → Prop where
  | hole : Fits .hole x
  | leaf : n ≤ m → Fits (.leaf c n) (.leaf d m)
  | stock : n ≤ m → Fits (.stock n) (.stock m)
  | spare : n ≤ m → Fits (.stock n) (.leaf c m)
  | tag : Fits x y → Fits (.tag b x) (.tag b y)
  | pair : Fits x y → Fits z w → Fits (.pair x z) (.pair y w)

theorem refl (x : Tags) : Fits x x := by
  induction x with
  | hole => exact .hole
  | leaf _ _ => exact .leaf (Nat.le_refl _)
  | stock _ => exact .stock (Nat.le_refl _)
  | tag _ _ h => exact .tag h
  | pair _ _ h i => exact .pair h i

def prepend (bs : List Bool) (x : Tags) : Tags := bs.foldr tag x

theorem Fits.prepend (bs : List Bool) (h : Fits x y) : Fits (x.prepend bs) (y.prepend bs) := by
  induction bs with
  | nil => exact h
  | cons _ _ ih => exact .tag ih

def side (right : Bool) : Tags → Tags
  | .pair l r => if right then r else l
  | _ => .hole

theorem Fits.side (h : Fits x y) (right : Bool) :
    Fits (x.side right) (y.side right) := by
  cases h with
  | pair l r => cases right; exact l; exact r
  | _ => exact .hole

/-- Count the actual cells of all marked buffers. The number in an
    observation can be stale, so only the actual leaf supplies the count. -/
def kept : Tags → Tags → Nat
  | .leaf _ _, .leaf n _ => n
  | .tag b a, .tag c x => if b == c then a.kept x else 0
  | .pair a b, .pair x y => a.kept x + b.kept y
  | _, _ => 0

theorem kept_prepend (bs : List Bool) (a x : Tags) :
    (a.prepend bs).kept (x.prepend bs) = a.kept x := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (tag b (a.prepend bs)).kept (tag b (x.prepend bs)) = _
    simpa [kept] using ih

theorem kept_pair (a x y : Tags) (h : a.Fits (.pair x y)) :
    a.kept (.pair x y) = (a.side false).kept x + (a.side true).kept y := by
  cases h <;> rfl

theorem kept_side_le (a x : Tags) (right : Bool) (h : a.Fits x) :
    (a.side right).kept (x.side right) ≤ a.kept x := by
  cases h with
  | pair _ _ => cases right; exact Nat.le_add_right _ _; exact Nat.le_add_left _ _
  | _ => exact Nat.zero_le _

def strip : List Bool → Tags → Option Tags
  | [], t => some t
  | _ :: _, .hole => some .hole
  | b :: bs, .tag c t => if b == c then strip bs t else none
  | _ :: _, _ => none

theorem Fits.strip_kept (bs : List Bool) (h : Fits x (y.prepend bs)) :
    ∃ t, x.strip bs = some t ∧ Fits t y ∧ t.kept y = x.kept (y.prepend bs) := by
  induction bs generalizing x with
  | nil => exact ⟨_, rfl, h, rfl⟩
  | cons b bs ih =>
    change Fits x (.tag b (y.prepend bs)) at h
    cases h with
    | hole => exact ⟨_, rfl, .hole, rfl⟩
    | tag h => simpa [Tags.strip, Tags.prepend, kept] using ih h

theorem Fits.strip (bs : List Bool) (h : Fits x (y.prepend bs)) :
    ∃ t, x.strip bs = some t ∧ Fits t y := by
  obtain ⟨t, ht, fit, _⟩ := h.strip_kept bs
  exact ⟨t, ht, fit⟩

end Tags

class Tagged (A : Type) where
  tags : A → Tags
  /-- Largest request that can succeed given a total cell allowance. -/
  room : A → Nat → Nat

export Tagged (tags room)

def available (b : Buffer) (total : Nat) :=
  let space := total - (1 + b.capacity)
  max (b.capacity - b.data.size)
    (if 2 * b.capacity ≤ space then space - b.data.size else 0)

instance : Tagged Buffer :=
  ⟨fun b => .leaf (1 + b.capacity) (b.capacity - b.data.size), available⟩
instance : Tagged Pending := ⟨fun p => .stock (held p - 1), fun _ _ => 0⟩
instance : Tagged Empty := ⟨Empty.elim, Empty.elim⟩
instance [Tagged A] [Tagged B] : Tagged (A ⊕ B) :=
  ⟨Sum.elim (fun a => .tag false (tags a)) (fun b => .tag true (tags b)), Sum.elim room room⟩

/-- A partial transformer on tag observations. Failure proves an
    incompatible branch. A successful approximation can still be loose. -/
structure Path where
  run : Tags → Option Tags
  size : Nat := 1

namespace Path

/-- Each fitting input observation gives a fitting output observation
    whose marked buffers occupy at most as many cells as at entry. -/
def Rel (p : Path) (x y : Tags) : Prop :=
  ∀ {a}, a.Fits x → ∃ b, p.run a = some b ∧ b.Fits y ∧ b.kept y ≤ a.kept x

def any : Path := ⟨fun _ => some .hole, 1⟩
def same : Path := ⟨some, 1⟩
def emit (bs : List Bool) : Path := ⟨fun _ => some (.prepend bs .hole), 1⟩
def push (b : Bool) : Path := ⟨fun t => some (.tag b t), 1⟩
def reserveMark (n : Nat) : Path := ⟨fun _ => some (.tag false (.stock n)), 1⟩

theorem any_rel : any.Rel x y := fun _ => ⟨_, rfl, .hole, Nat.zero_le _⟩
theorem same_rel : same.Rel x x := fun h => ⟨_, rfl, h, Nat.le_refl _⟩
theorem same_capacity {x y : Buffer} (cap : y.capacity = x.capacity)
    (len : y.data.size = x.data.size) :
    same.Rel (tags x) (tags y) := by
  simp only [tags, cap, len]
  exact same_rel

theorem reserveMark_rel {n m : Nat} (h : n ≤ m) :
    (reserveMark n).Rel x (.tag false (.stock m)) :=
  fun _ => ⟨_, rfl, .tag (.stock h), Nat.zero_le _⟩

theorem cancelMark_rel (p : Pending) (s : Nat) :
    same.Rel (tags p) (tags (Owned.cancel.run p s).out) := by
  intro a fit
  change a.Fits (.stock (held p - 1)) at fit
  cases fit with
  | hole => exact ⟨_, rfl, .hole, Nat.le_refl _⟩
  | stock h => exact ⟨_, rfl, .spare (Nat.le_trans h (cancel_spare p s)), Nat.le_refl _⟩

theorem emit_rel (bs : List Bool) (y : Tags) :
    (emit bs).Rel x (y.prepend bs) :=
  fun _ => ⟨_, rfl, Tags.Fits.hole.prepend bs, by rw [Tags.kept_prepend]; exact Nat.zero_le _⟩
theorem push_rel (b : Bool) : (push b).Rel x (.tag b x) :=
  fun h => ⟨_, rfl, .tag h, by simp [Tags.kept]⟩

/-- Bound the length of retained compositions even when each function
    calls the preceding one twice. Keep unconditional output information. -/
private def compact (p : Path) : Path :=
  if p.size > 64 then
    let out := p.run .hole
    ⟨fun _ => out, 1⟩
  else p

private theorem Rel.compact {p : Path} (h : p.Rel x y) : p.compact.Rel x y := by
  unfold Path.compact
  split
  · intro a _
    obtain ⟨b, hb, fit, le⟩ := h .hole
    exact ⟨b, hb, fit, Nat.le_trans le (Nat.zero_le _)⟩
  · exact h

def wrap (bs : List Bool) (p : Path) : Path :=
  compact ⟨fun t => (p.run t).map (Tags.prepend bs), p.size + 1⟩

theorem Rel.wrap {p : Path} (h : p.Rel x y) (bs : List Bool) :
    (p.wrap bs).Rel x (y.prepend bs) := by
  apply Rel.compact
  intro a ha
  obtain ⟨b, hb, fit, le⟩ := h ha
  exact ⟨_, by simp [hb], fit.prepend bs, by rw [Tags.kept_prepend]; exact le⟩

def enter (tag : Bool) (p : Path) : Path :=
  compact ⟨fun t => (t.strip [tag]).bind p.run, p.size + 1⟩

theorem Rel.enter {p : Path} (h : p.Rel x y) (tag : Bool) :
    (p.enter tag).Rel (.tag tag x) y := by
  apply Rel.compact
  intro a ha
  obtain ⟨b, hb, fit, eq⟩ := Tags.Fits.strip_kept (y := x) [tag] ha
  obtain ⟨c, hc, fc, le⟩ := h fit
  exact ⟨c, by simp [hb, hc], fc, eq ▸ le⟩

def pair (p q : Path) : Path :=
  compact ⟨fun t => do
    let x ← p.run (t.side false)
    let y ← q.run (t.side true)
    return .pair x y, p.size + q.size + 1⟩

theorem Rel.pair {p q : Path} (hp : p.Rel x y) (hq : q.Rel z w) :
    (p.pair q).Rel (.pair x z) (.pair y w) := by
  apply Rel.compact
  intro a ha
  obtain ⟨b, hb, fb, lb⟩ := hp (ha.side false)
  obtain ⟨c, hc, fc, lc⟩ := hq (ha.side true)
  exact ⟨_, by simp [hb, hc], fb.pair fc, by rw [Tags.kept_pair _ _ _ ha]; exact Nat.add_le_add lb lc⟩

private def chain (p q : Path) : Path :=
  ⟨fun t => (p.run t).bind q.run, p.size + q.size⟩

def seq (p q : Path) : Option Path :=
  let r := p.chain q
  if (r.run .hole).isSome then some r.compact else none

theorem Rel.seq {p q : Path} (h : p.Rel x y) (g : q.Rel y z) :
    ∃ r, p.seq q = some r ∧ r.Rel x z := by
  have both : (p.chain q).Rel x z := by
    intro a ha
    obtain ⟨b, hb, fb, lb⟩ := h ha
    obtain ⟨c, hc, fc, lc⟩ := g fb
    exact ⟨c, by simp [chain, hb, hc], fc, Nat.le_trans lc lb⟩
  obtain ⟨_, ok, _⟩ := both .hole
  exact ⟨(p.chain q).compact, by simp [Path.seq, ok], both.compact⟩

end Path
end V.Linear
