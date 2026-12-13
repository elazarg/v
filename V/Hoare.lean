import V.Checker

namespace V

/-- Assertions describe the register and the credits owned by this command. -/
abbrev Assertion := Nat → Nat → Prop

/-- Every run must succeed. The environment can keep arbitrary credits in reserve. -/
def Triple (P : Assertion) (a : Action) (Q : Assertion) : Prop :=
  ∀ x k reserve, P x k → ∃ y left, a x (k + reserve) = some (y, left + reserve) ∧ Q y left

def credit (P : Assertion) (extra : Nat) : Assertion :=
  fun x k => ∃ base, k = base + extra ∧ P x base

namespace Triple

variable {P Q R : Assertion} {a b : Action}

theorem consequence (h : Triple P a Q) (pre : ∀ x k, P' x k → P x k)
    (post : ∀ x k, Q x k → Q' x k) : Triple P' a Q' := by
  intro x k r hx
  obtain ⟨y, l, run, hy⟩ := h x k r (pre x k hx)
  exact ⟨y, l, run, post y l hy⟩

theorem frame (h : Triple P a Q) (extra : Nat) :
    Triple (credit P extra) a (credit Q extra) := by
  rintro x _ r ⟨base, rfl, hx⟩
  obtain ⟨y, l, run, hy⟩ := h x base (extra + r) hx
  exact ⟨y, l + extra, by simpa only [Nat.add_assoc] using run, l, rfl, hy⟩

theorem seq (ha : Triple P a Q) (hb : Triple Q b R) : Triple P (a.seq b) R := by
  intro x k r hx
  obtain ⟨y, l, run, hy⟩ := ha x k r hx
  obtain ⟨z, m, run', hz⟩ := hb y l r hy
  exact ⟨z, m, by simp [Action.seq, run, run'], hz⟩

theorem nop (P : Assertion) : Triple P .nop P := by
  intro x k _ hx
  exact ⟨x, k, rfl, hx⟩

theorem tick (f : Nat → Nat) (step : ∀ x k, P x k → Q (f x) k) :
    Triple (credit P 1) (.tick f) Q := by
  rintro x _ r ⟨k, rfl, hx⟩
  exact ⟨f x, k, by rw [Nat.add_right_comm]; rfl, step x k hx⟩

/-- Calls pay one tick before transferring control to the body. -/
theorem call (h : Triple P a Q) : Triple (credit P 1) (.seq (.tick id) a) Q :=
  (tick id (fun _ _ h => h)).seq h

theorem loop (I : Nat → Assertion) (n : Nat)
    (step : ∀ i, i < n → Triple (I i) a (I (i+1))) :
    Triple (I 0) (.loop a n) (I n) := by
  induction n generalizing I with
  | zero => exact nop _
  | succ n ih =>
    exact (step 0 (Nat.zero_lt_succ _)).seq
      (ih (fun i => I (i+1)) (fun i hi => step (i+1) (Nat.succ_lt_succ hi)))

/-- The test pays one tick. Each arm may use its own precondition. -/
theorem ifZero
    (hz : Triple (fun x k => P x k ∧ x = 0) a Q)
    (hp : Triple (fun x k => P x k ∧ x ≠ 0) b Q) :
    Triple (credit P 1) (.seq (.tick id) (.branch a b)) Q := by
  apply Triple.call
  intro x k r h
  by_cases hx : x = 0
  · simpa only [Action.branch, hx, ↓reduceIte] using hz x k r ⟨h, hx⟩
  · simpa only [Action.branch, hx, ↓reduceIte] using hp x k r ⟨h, hx⟩

end Triple

/-- The public contract suffices to run the body. Any slack is returned.
    For exact contracts the entire budget is spent, preserving the reserve. -/
theorem Summary.guarantee (s : Summary) (n x reserve : Nat) :
    ∃ slack, s.code.run n x (s.bound.eval n x + reserve) =
        some (s.code.effect n x, slack + reserve) ∧
      slack + s.code.work n x = s.bound.eval n x ∧ (s.precise = true → slack = 0) := by
  obtain ⟨hle, heq⟩ := s.sound n x
  refine ⟨s.bound.eval n x - s.code.work n x, ?_, by omega, fun hp => by rw [heq hp, Nat.sub_self]⟩
  rw [s.code.run_exact n x, ite_eq_left (by omega)]
  rw [show s.bound.eval n x + reserve - s.code.work n x =
    s.bound.eval n x - s.code.work n x + reserve by omega]

theorem Summary.triple (s : Summary) (n x : Nat) :
    Triple (fun y k => y = x ∧ k = s.bound.eval n x) (s.code.run n)
      (fun y left => y = s.code.effect n x ∧ left + s.code.work n x = s.bound.eval n x ∧
        (s.precise = true → left = 0)) := by
  rintro _ _ r ⟨rfl, rfl⟩
  obtain ⟨l, h, h'⟩ := s.guarantee n _ r
  exact ⟨_, l, h, rfl, h'⟩

/-- Fuel and stack reserves compose independently. No extra fuel can be
    required when the caller changes the amount of free stack above this bound. -/
theorem Summary.stackTriple (s : Summary) (n x frames : Nat) (h : s.frames ≤ frames) :
    Triple (fun y k => y = x ∧ k = s.bound.eval n x) (s.code.runStack n frames)
      (fun y left => y = s.code.effect n x ∧ (s.post.get x).holds y ∧
        left + s.code.work n x = s.bound.eval n x ∧ (s.precise = true → left = 0)) := by
  rw [Code.runStack_eq (Nat.le_trans s.safe h)]
  apply (s.triple n x).consequence (fun _ _ h => h)
  rintro y k ⟨rfl, rest⟩
  exact ⟨rfl, s.postOk n x, rest⟩

/-- A derivation in source order, with exactly the earlier entries in scope. -/
inductive Checked : List Entry → List Decl → List Entry → Prop where
  | done : Checked env [] env.reverse
  | step : Implements env d e → Checked (e :: env) ds out → Checked env (d :: ds) out

private theorem checkFrom_sound {env ds out} (h : checkFrom env ds = .ok out) :
    Checked env ds out := by
  induction ds generalizing env with
  | nil =>
    simp [checkFrom] at h
    subst out
    exact .done
  | cons d ds ih =>
    cases he : checkDecl env d with
    | error err => simp [checkFrom, he] at h
    | ok e =>
      exact .step e.property (ih (by simpa [checkFrom, he] using h))

/-- All declarations are accounted for and every exported interface has a total
    resource triple, including results obtained by inference. -/
theorem check_sound {ds out} (h : check ds = .ok out) :
    Checked [] ds out ∧ ∀ e ∈ out, ∀ n x frames, e.frames ≤ frames →
      Triple (fun y k => y = x ∧ k = e.bound.eval n x) (e.code.runStack n frames)
        (fun y left => y = e.code.effect n x ∧ (e.post.get x).holds y ∧
          left + e.code.work n x = e.bound.eval n x ∧
          (e.precise = true → left = 0)) :=
  ⟨checkFrom_sound h, fun e _ => e.toSummary.stackTriple⟩

end V
