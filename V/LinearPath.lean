import V.Owned
import V.LinearInterval

namespace V.Linear
open Owned

/-- A leaf marks a buffer whose cells we track. Both leaf and stock give
    a lower bound on spare slots, but stock alone marks no cells.
    A hole may stand for an entire subtree. -/
inductive Tags where
  | hole
  | leaf (cells spare : Nat)
  | stock (spare : Endpoint)
  | tag (side : Bool) (payload : Tags)
  | pair (left right : Tags)
  deriving Inhabited

namespace Tags

inductive Fits (v : Valuation) : Tags → Tags → Prop where
  | hole : Fits v .hole x
  | leaf : n ≤ m → Fits v (.leaf c n) (.leaf d m)
  | stock : Endpoint.eval v n ≤ Endpoint.eval v m → Fits v (.stock n) (.stock m)
  | spare : Endpoint.eval v n ≤ m → Fits v (.stock n) (.leaf c m)
  | tag : Fits v x y → Fits v (.tag b x) (.tag b y)
  | pair : Fits v x y → Fits v z w → Fits v (.pair x z) (.pair y w)

variable {v : Valuation}

theorem refl (x : Tags) : Fits v x x := by
  induction x with
  | hole => exact .hole
  | leaf _ _ => exact .leaf (Nat.le_refl _)
  | stock _ => exact .stock (Nat.le_refl _)
  | tag _ _ h => exact .tag h
  | pair _ _ h i => exact .pair h i

def prepend (bs : List Bool) (x : Tags) : Tags := bs.foldr tag x

theorem Fits.prepend (bs : List Bool) (h : Fits v x y) : Fits v (x.prepend bs) (y.prepend bs) := by
  induction bs with
  | nil => exact h
  | cons _ _ ih => exact .tag ih

def side (right : Bool) : Tags → Tags
  | .pair l r => if right then r else l
  | _ => .hole

theorem Fits.side (h : Fits v x y) (right : Bool) :
    Fits v (x.side right) (y.side right) := by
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

theorem kept_pair (a x y : Tags) (h : a.Fits v (.pair x y)) :
    a.kept (.pair x y) = (a.side false).kept x + (a.side true).kept y := by
  cases h <;> rfl

theorem kept_side_le (a x : Tags) (right : Bool) (h : a.Fits v x) :
    (a.side right).kept (x.side right) ≤ a.kept x := by
  cases h with
  | pair _ _ => cases right; exact Nat.le_add_right _ _; exact Nat.le_add_left _ _
  | _ => exact Nat.zero_le _

def strip : List Bool → Tags → Option Tags
  | [], t => some t
  | _ :: _, .hole => some .hole
  | b :: bs, .tag c t => if b == c then strip bs t else none
  | _ :: _, _ => none

theorem Fits.strip_kept (bs : List Bool) (h : Fits v x (y.prepend bs)) :
    ∃ t, x.strip bs = some t ∧ Fits v t y ∧ t.kept y = x.kept (y.prepend bs) := by
  induction bs generalizing x with
  | nil => exact ⟨_, rfl, h, rfl⟩
  | cons b bs ih =>
    change Fits v x (.tag b (y.prepend bs)) at h
    cases h with
    | hole => exact ⟨_, rfl, .hole, rfl⟩
    | tag h => simpa [Tags.strip, Tags.prepend, kept] using ih h

theorem Fits.strip (bs : List Bool) (h : Fits v x (y.prepend bs)) :
    ∃ t, x.strip bs = some t ∧ Fits v t y := by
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
instance : Tagged Pending := ⟨fun p => .stock (.lit (held p - 1)), fun _ _ => 0⟩
instance : Tagged Empty := ⟨Empty.elim, Empty.elim⟩
instance [Tagged A] [Tagged B] : Tagged (A ⊕ B) :=
  ⟨Sum.elim (fun a => .tag false (tags a)) (fun b => .tag true (tags b)), Sum.elim room room⟩

/-- A partial transformer on tag observations. Failure proves an
    incompatible branch. A successful approximation can still be loose. -/
structure Path where
  runWith : Context → Tags → Option Tags
  size : Nat := 1

namespace Path

def run (p : Path) := p.runWith Context.identity

variable {xs : Vector Word k}

/-- Quantifying over all valid caller contexts makes an edge reusable
    under renaming, argument substitution and closing local binders. -/
def Rel (p : Path) (args : Vector Word k) (x y : Tags) : Prop :=
  ∀ {ctx : Context} {v : Valuation}, Context.Valid ctx v args →
    ∀ {a}, a.Fits v x → ∃ b, p.runWith ctx a = some b ∧ b.Fits v y ∧ b.kept y ≤ a.kept x

theorem Rel.identity {p : Path} (h : p.Rel xs x y) {a} (fit : a.Fits (valuation xs) x) :
    ∃ b, p.run a = some b ∧ b.Fits (valuation xs) y ∧ b.kept y ≤ a.kept x :=
  h (Context.identity_valid xs) fit

def any : Path := ⟨fun _ _ => some .hole, 1⟩
def same : Path := ⟨fun _ => some, 1⟩
def emit (bs : List Bool) : Path := ⟨fun _ _ => some (.prepend bs .hole), 1⟩
def push (b : Bool) : Path := ⟨fun _ t => some (.tag b t), 1⟩

theorem any_rel : any.Rel xs x y := fun {_ _} _ {_} _ => ⟨_, rfl, .hole, Nat.zero_le _⟩
theorem same_rel : same.Rel xs x x := fun {_ _} _ {_} h => ⟨_, rfl, h, Nat.le_refl _⟩
theorem same_capacity {x y : Buffer} (cap : y.capacity = x.capacity)
    (len : y.data.size = x.data.size) :
    same.Rel xs (tags x) (tags y) := by
  simp only [tags, cap, len]
  exact same_rel

theorem cancelMark_rel (p : Pending) (s : Nat) :
    same.Rel xs (tags p) (tags (Owned.cancel.run p s).out) := by
  intro ctx v _ a fit
  change a.Fits v (.stock (.lit (held p - 1))) at fit
  cases fit with
  | hole => exact ⟨_, rfl, .hole, Nat.le_refl _⟩
  | stock h => exact ⟨_, rfl, .spare (Nat.le_trans h (cancel_spare p s)), Nat.le_refl _⟩

theorem emit_rel (bs : List Bool) (y : Tags) :
    (emit bs).Rel xs x (y.prepend bs) :=
  fun {_ _} _ {_} _ => ⟨_, rfl, Tags.Fits.hole.prepend bs, by rw [Tags.kept_prepend]; exact Nat.zero_le _⟩
theorem push_rel (b : Bool) : (push b).Rel xs x (.tag b x) :=
  fun {_ _} _ {_} h => ⟨_, rfl, .tag h, by simp [Tags.kept]⟩

/-- At the path limit, cache only unconditional output facts. Erase the
    argument context as well as the input so no deferred chain survives. -/
private def compact (p : Path) : Path :=
  if p.size > 64 then
    let out := p.runWith Context.unknown .hole
    ⟨fun _ _ => out, 1⟩
  else p

private theorem Rel.compact {p : Path} (h : p.Rel xs x y) : p.compact.Rel xs x y := by
  unfold Path.compact
  split
  · intro ctx v _ a _
    obtain ⟨b, hb, fit, le⟩ := h (Context.unknown_valid v xs) .hole
    exact ⟨b, hb, fit, Nat.le_trans le (Nat.zero_le _)⟩
  · exact h

def rebind (p : Path) (f : Context → Context) : Path :=
  compact ⟨fun ctx => p.runWith (f ctx), p.size + 1⟩

theorem Rel.rebind {p : Path} {ys : Vector Word j} (h : p.Rel ys x y)
    {f : Context → Context}
    (valid : ∀ {ctx v}, Context.Valid ctx v xs → Context.Valid (f ctx) v ys) :
    (p.rebind f).Rel xs x y := by
  apply Rel.compact
  exact fun hv => h (valid hv)

def wrap (bs : List Bool) (p : Path) : Path :=
  compact ⟨fun ctx t => (p.runWith ctx t).map (Tags.prepend bs), p.size + 1⟩

theorem Rel.wrap {p : Path} (h : p.Rel xs x y) (bs : List Bool) :
    (p.wrap bs).Rel xs x (y.prepend bs) := by
  apply Rel.compact
  intro ctx v hv a ha
  obtain ⟨b, hb, fit, le⟩ := h hv ha
  exact ⟨_, by simp [hb], fit.prepend bs, by rw [Tags.kept_prepend]; exact le⟩

def enter (tag : Bool) (p : Path) : Path :=
  compact ⟨fun ctx t => (t.strip [tag]).bind (p.runWith ctx), p.size + 1⟩

theorem Rel.enter {p : Path} (h : p.Rel xs x y) (tag : Bool) :
    (p.enter tag).Rel xs (.tag tag x) y := by
  apply Rel.compact
  intro ctx v hv a ha
  obtain ⟨b, hb, fit, eq⟩ := Tags.Fits.strip_kept (y := x) [tag] ha
  obtain ⟨c, hc, fc, le⟩ := h hv fit
  exact ⟨c, by simp [hb, hc], fc, eq ▸ le⟩

def pair (p q : Path) : Path :=
  compact ⟨fun ctx t => do
    let x ← p.runWith ctx (t.side false)
    let y ← q.runWith ctx (t.side true)
    return .pair x y, p.size + q.size + 1⟩

theorem Rel.pair {p q : Path} (hp : p.Rel xs x y) (hq : q.Rel xs z w) :
    (p.pair q).Rel xs (.pair x z) (.pair y w) := by
  apply Rel.compact
  intro ctx v hv a ha
  obtain ⟨b, hb, fb, lb⟩ := hp hv (ha.side false)
  obtain ⟨c, hc, fc, lc⟩ := hq hv (ha.side true)
  exact ⟨_, by simp [hb, hc], fb.pair fc, by rw [Tags.kept_pair _ _ _ ha]; exact Nat.add_le_add lb lc⟩

private def chain (p q : Path) : Path :=
  ⟨fun ctx t => (p.runWith ctx t).bind (q.runWith ctx), p.size + q.size⟩

def seq (p q : Path) : Option Path :=
  let r := p.chain q
  if (r.run .hole).isSome then some r.compact else none

theorem Rel.seq {p q : Path} (h : p.Rel xs x y) (g : q.Rel xs y z) :
    ∃ r, p.seq q = some r ∧ r.Rel xs x z := by
  have both : (p.chain q).Rel xs x z := by
    intro ctx v hv a ha
    obtain ⟨b, hb, fb, lb⟩ := h hv ha
    obtain ⟨c, hc, fc, lc⟩ := g hv fb
    exact ⟨c, by simp [chain, hb, hc], fc, Nat.le_trans lc lb⟩
  obtain ⟨_, ok, _⟩ := both.identity .hole
  exact ⟨(p.chain q).compact, by simp [Path.seq, ok], both.compact⟩

end Path
end V.Linear
