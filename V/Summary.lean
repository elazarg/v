import V.Receipt

namespace V

/-- The interface combines consumable work, reusable capacity, and a register
    postcondition that determines which price a following instruction can use. -/
structure Summary where
  code : Code
  bound : Cases
  precise : Bool
  frames : Nat
  post : Split Sign
  sound : ∀ n x, code.work n x ≤ bound.eval n x ∧
    (precise = true → code.work n x = bound.eval n x)
  safe : code.depth ≤ frames
  postOk : ∀ n x, (post.get x).holds (code.effect n x)
  receipt : Option (Receipt code) := none

namespace Summary

private theorem fixedCost (s : Summary) (hp : s.precise) (hu : s.bound.uniform) (n x : Nat) :
    s.code.work n x = s.bound.zero.eval n := by
  exact ((s.sound n x).2 hp).trans (Cases.eval_uniform hu n x)

/-- Recover an output price from an exact entry price if we can identify
    the input class from the output, or the two prices already agree. -/
def deriveReceipt (s : Summary) : Option (Receipt s.code) :=
  match s.receipt with
  | some r => some r
  | none =>
    if hp : s.precise then
      if hu : s.bound.uniform then
        some ⟨.pure s.bound.zero, fun n x => by
          simp only [Cases.eval, Split.get_pure, s.fixedCost hp hu]⟩
      else if hz : s.post.zero = .zero ∧ s.post.pos = .pos then
        some ⟨s.bound, fun n x => by
          have hh := s.postOk n x
          rw [(s.sound n x).2 hp]
          by_cases hx : x = 0
          · have h : s.code.effect n x = 0 := by
              simpa [Split.get, hx, hz.1, Sign.holds] using hh
            rw [h, hx]
          · have h : s.code.effect n x ≠ 0 := by
              simpa [Split.get, hx, hz.2, Sign.holds] using hh
            simp [Cases.eval, Split.get, h, hx]⟩
      else none
    else none

def skip : Summary where
  code := .skip
  bound := .pure (.lit 0)
  precise := true
  frames := 0
  post := ⟨.zero, .pos⟩
  sound n x := by simp [Cases.eval, Code.work, Cost.eval]
  safe := Nat.le_refl _
  postOk n x := by simp [Split.get, Code.effect]; split <;> assumption

def inc : Summary where
  code := .inc
  bound := .pure (.lit 1)
  precise := true
  frames := 0
  post := .pure .pos
  sound n x := by simp [Cases.eval, Code.work, Cost.eval]
  safe := Nat.le_refl _
  postOk n x := by simp [Code.effect, Sign.holds]

def dec : Summary where
  code := .dec
  bound := .pure (.lit 1)
  precise := true
  frames := 0
  post := ⟨.zero, .unknown⟩
  sound n x := by simp [Cases.eval, Code.work, Cost.eval]
  safe := Nat.le_refl _
  postOk n x := by cases x <;> simp [Code.effect, Sign.holds, Split.get]

def weaken (s : Summary) (c : Cases)
    (fits : ∀ n x, s.bound.eval n x ≤ c.eval n x) : Summary :=
  { s with
    bound := c
    precise := false
    receipt := none
    sound := fun n x => ⟨Nat.le_trans (s.sound n x).1 (fits n x), by simp⟩ }

private def ordinarySeq (a b : Summary) : Summary where
  code := .seq a.code b.code
  receipt :=
    if hp : a.precise then
      if hu : a.bound.uniform then
        b.deriveReceipt.map (fun r => r.prepend a.bound.zero (a.fixedCost hp hu))
      else none
    else none
  bound := a.bound.zip .add (a.post.map (·.price b.bound))
  precise := (a.precise && b.precise) && a.post.both (·.precise b.bound)
  frames := max a.frames b.frames
  post := a.post.map (·.next b.post)
  sound n x := by
    have ha := a.sound n x
    have hb := b.sound n (a.code.effect n x)
    have h := Sign.price_sound (a.postOk n x) b.bound n
    simp only [Code.work, Cases.eval, Split.get_zip, Split.get_map, Cost.eval]
    refine ⟨Nat.add_le_add ha.1 (Nat.le_trans hb.1 h.1), fun hp => ?_⟩
    obtain ⟨hab, hf⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨pa, pb⟩ := Bool.and_eq_true_iff.mp hab
    rw [ha.2 pa, hb.2 pb, h.2 (Split.both_get hf x)]
    rfl
  safe := Nat.max_le.mpr ⟨Nat.le_trans a.safe (Nat.le_max_left _ _),
    Nat.le_trans b.safe (Nat.le_max_right _ _)⟩
  postOk n x := by
    rw [Split.get_map]
    exact Sign.next_sound (a.postOk n x) (b.postOk n _)

/-- Add the receipt and continuation *before* forgetting the intermediate
    register. The postcondition of the prefix restricts which totals each
    entry can reach. A unique total and an exact continuation give equality. -/
private def correlated (a b : Summary) (r : Receipt a.code) : Summary :=
  let totals : Cases := r.cost.zip .add b.bound
  { ordinarySeq a b with
    bound := a.post.map (·.price totals)
    precise := b.precise && a.post.both (·.precise totals)
    sound := fun n x => by
      have cost := b.sound n (a.code.effect n x)
      have reach := Sign.price_sound (a.postOk n x) totals n
      have sum : totals.eval n (a.code.effect n x) =
          a.code.work n x + b.bound.eval n (a.code.effect n x) := by
        rw [r.exactCost]
        simp only [totals, Cases.eval, Split.get_zip, Cost.eval]
      simp only [Cases.eval, Split.get_map]
      rw [sum] at reach
      refine ⟨Nat.le_trans (Nat.add_le_add_left cost.1 _) reach.1, fun h => ?_⟩
      obtain ⟨exactB, classes⟩ := Bool.and_eq_true_iff.mp h
      change a.code.work n x + b.code.work n (a.code.effect n x) = _
      rw [cost.2 exactB]
      exact reach.2 (Split.both_get classes x) }

/-- A receipt can include a costly unreachable output, or the prefix may
    already have a tighter entry bound. Keep the ordinary proof in those
    cases. The choice affects prices only, never the resolved code. -/
def seq (a b : Summary) : Summary :=
  let s := ordinarySeq a b
  let best : {t : Summary // t.code = s.code} :=
    if s.precise then ⟨s, rfl⟩ else
    match a.deriveReceipt with
    | none => ⟨s, rfl⟩
    | some r =>
      let t := correlated a b r
      if t.precise || t.bound.le s.bound then ⟨t, rfl⟩ else ⟨s, rfl⟩
  { s with
    bound := best.val.bound
    precise := best.val.precise
    sound := fun n x => by simpa only [best.property] using best.val.sound n x }

def call (a : Summary) : Summary where
  code := .call a.code
  receipt := a.deriveReceipt.map Receipt.call
  bound := a.bound.map (.add (.lit 1))
  precise := a.precise
  frames := a.frames + 1
  post := a.post
  sound n x := by
    simp only [Cases.eval, Split.get_map, Cost.eval]
    exact ⟨Nat.add_le_add_left (a.sound n x).1 1,
      fun h => congrArg (1 + ·) ((a.sound n x).2 h)⟩
  safe := Nat.succ_le_succ a.safe
  postOk := a.postOk

def ifZero (a b : Summary) : Summary where
  code := .ifZero a.code b.code
  bound := ⟨.add (.lit 1) a.bound.zero, .add (.lit 1) b.bound.pos⟩
  precise := a.precise && b.precise
  frames := max a.frames b.frames
  post := ⟨a.post.zero, b.post.pos⟩
  sound n x := by
    by_cases h : x = 0
    · have ha := a.sound n x
      simp only [Cases.eval, Split.get, Code.work, Cost.eval, h, ↓reduceIte] at ha ⊢
      exact ⟨Nat.add_le_add_left ha.1 1,
        fun hp => congrArg (1 + ·) (ha.2 (Bool.and_eq_true_iff.mp hp).1)⟩
    · have hb := b.sound n x
      simp only [Cases.eval, Split.get, Code.work, Cost.eval, h, ↓reduceIte] at hb ⊢
      exact ⟨Nat.add_le_add_left hb.1 1,
        fun hp => congrArg (1 + ·) (hb.2 (Bool.and_eq_true_iff.mp hp).2)⟩
  safe := Nat.max_le.mpr ⟨Nat.le_trans a.safe (Nat.le_max_left _ _),
    Nat.le_trans b.safe (Nat.le_max_right _ _)⟩
  postOk n x := by
    by_cases h : x = 0
    · simpa only [Split.get, Code.effect, h, ↓reduceIte] using a.postOk n x
    · simpa only [Split.get, Code.effect, h, ↓reduceIte] using b.postOk n x

private theorem iterations (a : Summary) (n x i : Nat) :
    let f := a.code.effect n
    let s := a.post.invariant.get x
    let k := 1 + (s.price a.bound).eval n
    let charge := Action.total (fun y => 1 + a.code.work n y) f i
    ∀ y, s.holds y → s.holds (Action.iter f i y) ∧ charge y ≤ i * k ∧
      (a.precise → s.precise a.bound → charge y = i * k) := by
  induction i with
  | zero => simp [Action.iter, Action.total]
  | succ i ih =>
    intro f s k charge y hy
    have stay := (a.post.invariant_sound x).2 y (f y) hy (a.postOk n y)
    obtain ⟨post, cost, eq⟩ := ih (f y) stay
    have h := Sign.price_sound hy a.bound n
    have one := a.sound n y
    refine ⟨post, ?_, ?_⟩
    · rw [Nat.succ_mul, Nat.add_comm (i * k)]
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans one.1 h.1) 1) cost
    · intro hp hs
      rw [Nat.succ_mul, Nat.add_comm (i * k)]
      unfold charge
      simp only [Action.total, one.2 hp, h.2 hs]
      exact congrArg (k + ·) (eq hp hs)

def repeatN (a : Summary) : Summary where
  code := .repeatN a.code
  bound := a.post.invariant.map fun s =>
    .add (.lit 1) (.mul .param (.add (.lit 1) (s.price a.bound)))
  precise := a.precise && a.post.invariant.both (·.precise a.bound)
  frames := a.frames
  post := a.post.invariant
  sound n x := by
    obtain ⟨_, h, eq⟩ := a.iterations n x n x (a.post.invariant_sound x).1
    simp only [Cases.eval, Split.get_map, Cost.eval]
    refine ⟨Nat.add_le_add_left h 1, fun hp => ?_⟩
    obtain ⟨pa, ps⟩ := Bool.and_eq_true_iff.mp hp
    exact congrArg (1 + ·) (eq pa (Split.both_get ps x))
  safe := a.safe
  postOk n x := (a.iterations n x n x (a.post.invariant_sound x).1).1

end Summary
end V
