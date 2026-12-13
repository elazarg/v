import V.Polynomial

namespace V

/-- A finite partition of the entry register, shared by prices and postconditions. -/
structure Split (α : Type) where
  zero : α
  pos : α

def Split.get (a : Split α) (x : Nat) := if x = 0 then a.zero else a.pos
def Split.pure (a : α) : Split α := ⟨a, a⟩
def Split.map (f : α → β) (a : Split α) : Split β := ⟨f a.zero, f a.pos⟩
def Split.zip (f : α → β → γ) (a : Split α) (b : Split β) : Split γ :=
  ⟨f a.zero b.zero, f a.pos b.pos⟩

@[simp] theorem Split.get_map (f : α → β) (a : Split α) (x : Nat) :
    (a.map f).get x = f (a.get x) := by simp [get, map]; split <;> rfl
@[simp] theorem Split.get_zip (f : α → β → γ) (a : Split α) (b : Split β) (x : Nat) :
    (a.zip f b).get x = f (a.get x) (b.get x) := by simp [get, zip]; split <;> rfl
@[simp] theorem Split.get_pure (a : α) (x : Nat) :
    (Split.pure a).get x = a := by simp [get, pure]

abbrev Cases := Split Cost

namespace Cases

def eval (c : Cases) (n x : Nat) := (c.get x).eval n

def normalize (c : Cases) : Cases := c.map Cost.normalize

theorem eval_normalize (c : Cases) (n x : Nat) :
    c.normalize.eval n x = c.eval n x := by simp [eval, normalize, Cost.eval_normalize]

def pretty (c : Cases) : String :=
  let a := c.zero.pretty
  let b := c.pos.pretty
  if a == b then a else s!"ifzero({a}, {b})"

def le (c d : Cases) : Bool := c.zero.le d.zero && c.pos.le d.pos

theorem le_sound {c d : Cases} (h : c.le d) (n x : Nat) : c.eval n x ≤ d.eval n x := by
  obtain ⟨hz, hp⟩ := Bool.and_eq_true_iff.mp h
  unfold eval Split.get
  split
  · exact Cost.le_sound hz n
  · exact Cost.le_sound hp n

def uniform (c : Cases) := c.zero.le c.pos && c.pos.le c.zero

theorem eval_uniform {c : Cases} (h : c.uniform) (n x : Nat) :
    c.eval n x = c.zero.eval n := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  simp only [eval, Split.get]
  split
  · rfl
  · exact Nat.le_antisymm (Cost.le_sound b n) (Cost.le_sound a n)

end Cases

/-- An inferred fact about the register result. Unknown forgets its zero test. -/
inductive Sign where
  | zero
  | pos
  | unknown
  deriving DecidableEq

namespace Sign

def holds : Sign → Nat → Prop
  | .zero, x => x = 0
  | .pos, x => x ≠ 0
  | .unknown, _ => True

def next (s : Sign) (post : Split Sign) : Sign :=
  match s with
  | .zero => post.zero
  | .pos => post.pos
  | .unknown => if post.zero = post.pos then post.zero else .unknown

theorem next_sound {s : Sign} {post : Split Sign} {x y : Nat}
    (h : s.holds x) (h' : (post.get x).holds y) : (s.next post).holds y := by
  cases s with
  | zero => simpa [next, Split.get, show x = 0 from h] using h'
  | pos => simpa [next, Split.get, show x ≠ 0 from h] using h'
  | unknown =>
    simp only [next]
    split
    · rename_i eq
      simpa [Split.get, ← eq] using h'
    · trivial

def price (s : Sign) (c : Cases) : Cost :=
  match s with
  | .zero => c.zero
  | .pos => c.pos
  | .unknown => if c.uniform then c.zero else c.zero.join c.pos

def precise (s : Sign) (c : Cases) : Bool :=
  match s with
  | .unknown => c.uniform
  | _ => true

theorem price_sound {s : Sign} {x : Nat} (h : s.holds x) (c : Cases) (n : Nat) :
    c.eval n x ≤ (s.price c).eval n ∧ (s.precise c → c.eval n x = (s.price c).eval n) := by
  cases s with
  | zero => simp [Cases.eval, Split.get, show x = 0 from h, price]
  | pos => simp [Cases.eval, Split.get, show x ≠ 0 from h, price]
  | unknown =>
    by_cases hu : c.uniform
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hu
      have eq := Nat.le_antisymm (Cost.le_sound a n) (Cost.le_sound b n)
      simp [Cases.eval, Split.get, price, hu]
      split <;> simp [eq]
    · simp [Cases.eval, Split.get, price, precise, hu]
      split
      · exact Cost.le_join_left _ _ _
      · exact Cost.le_join_right _ _ _

end Sign

namespace Split

def both (ss : Split Sign) (p : Sign → Bool) := p ss.zero && p ss.pos

theorem both_get {ss : Split Sign} {p : Sign → Bool} (h : ss.both p) (x : Nat) :
    p (ss.get x) := by
  obtain ⟨hz, hp⟩ := Bool.and_eq_true_iff.mp h
  unfold get
  split <;> assumption

/-- A loop preserves a zero test only when the body preserves that class.
    The initial state itself is possible because the loop may execute zero times. -/
def invariant (post : Split Sign) : Split Sign :=
  ⟨if post.zero = .zero then .zero else .unknown,
   if post.pos = .pos then .pos else .unknown⟩

theorem invariant_sound (post : Split Sign) (x : Nat) :
    (post.invariant.get x).holds x ∧
    ∀ y t, (post.invariant.get x).holds y → (post.get y).holds t →
      (post.invariant.get x).holds t := by
  by_cases hx : x = 0
  · by_cases hz : post.zero = .zero
    · simp +contextual [get, invariant, hx, hz, Sign.holds]
    · simp [get, invariant, hx, hz, Sign.holds]
  · by_cases hp : post.pos = .pos
    · simp only [get, invariant, hx, hp, ↓reduceIte]
      refine ⟨hx, fun y t hy ht => ?_⟩
      simpa [show y ≠ 0 from hy] using ht
    · simp [get, invariant, hx, hp, Sign.holds]

end Split
end V
