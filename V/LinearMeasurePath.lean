import V.LinearSpare

namespace V.Linear

/-- A spare count used as a word cannot exceed the largest word. -/
def Endpoint.clip : Endpoint → Endpoint
  | .lit n => .lit (min n (radix - 1))
  | .param i => .param i

theorem Endpoint.eval_clip (n : Endpoint) (v : Valuation) :
    n.clip.eval v = min (n.eval v) (radix - 1) := by
  cases n with
  | lit => rfl
  | param i => exact (Nat.min_eq_left (Nat.le_sub_one_of_lt (v i).isLt)).symm

inductive MeasureStep where
  | field (right : Bool)
  | unwrap
  deriving DecidableEq, Repr

abbrev MeasurePath := List MeasureStep

namespace MeasurePath

/-- Missing structure supplies no known spare slots. -/
def read : MeasurePath → Tags → Endpoint
  | [], t => t.freeSlots
  | .field false :: ps, .pair x _ => read ps x
  | .field true :: ps, .pair _ y => read ps y
  | .unwrap :: ps, .tag false x => read ps x
  | _ :: _, _ => .lit 0

def mark : MeasurePath → Endpoint → Tags
  | [], n => .stock n
  | .field false :: ps, n => .pair (mark ps n) .hole
  | .field true :: ps, n => .pair .hole (mark ps n)
  | .unwrap :: ps, n => .tag false (mark ps n)

theorem mono (path : MeasurePath) {x y : Tags} {v : Valuation} (h : x.Fits v y) :
    (path.read x).eval v ≤ (path.read y).eval v := by
  induction path generalizing x y with
  | nil => exact h.freeSlots
  | cons p ps ih =>
    cases p with
    | field b =>
      cases h with
      | pair l r => cases b; exact ih l; exact ih r
      | _ => cases b <;> exact Nat.zero_le _
    | unwrap =>
      cases h with
      | @tag _ _ b h => cases b; exact ih h; exact Nat.zero_le _
      | _ => exact Nat.zero_le _

/-- A positive reading witnesses the whole path. At its tip a symbolic
    stock can be interpreted at the same word used for the mark. -/
theorem seed (path : MeasurePath) (x : Tags) (v : Valuation)
    (pos : 0 < (path.read x).clip.eval v) :
    ∃ w : Word, w.val = (path.read x).clip.eval v ∧
      (path.mark (.param 0)).Fits (fun _ => w) x := by
  induction path generalizing x with
  | nil =>
    let w : Word := ⟨x.freeSlots.clip.eval v, by
      rw [Endpoint.eval_clip]
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)⟩
    refine ⟨w, rfl, ?_⟩
    have le : w.val ≤ x.freeSlots.eval v := by
      unfold w
      simp only [Endpoint.eval_clip]
      exact Nat.min_le_left _ _
    cases x with
    | leaf => exact .spare le
    | stock n =>
      cases n with
      | lit => exact .stock le
      | param => exact .stock (Nat.le_refl _)
    | _ => exact absurd pos (Nat.lt_irrefl 0)
  | cons p ps ih =>
    cases p with
    | field b =>
      cases b <;> cases x <;> try exact absurd pos (Nat.lt_irrefl 0)
      · obtain ⟨w, hw, h⟩ := ih _ pos
        exact ⟨w, hw, .pair h .hole⟩
      · obtain ⟨w, hw, h⟩ := ih _ pos
        exact ⟨w, hw, .pair .hole h⟩
    | unwrap =>
      cases x with
      | tag b t =>
        cases b with
        | false =>
          obtain ⟨w, hw, h⟩ := ih t pos
          exact ⟨w, hw, .tag h⟩
        | true => exact absurd pos (Nat.lt_irrefl 0)
      | _ => exact absurd pos (Nat.lt_irrefl 0)

end MeasurePath
end V.Linear
