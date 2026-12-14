import V.Linear

namespace V.Linear.Code
open Owned

variable {k : Nat}

/-- A literal can extend the spare count on a tracked leaf. A symbolic
    minimum needs a stock tag since leaf counts are natural numbers. -/
private def freed : Endpoint → Tags → Tags
  | .lit m, .leaf c s => .leaf c (s + m)
  | .lit m, .stock (.lit s) => .stock (.lit (s + m))
  | .lit 0, t => t
  | e, _ => .stock e

private def trimMark (n : Operand k) : Path :=
  ⟨fun ctx t => some (freed (n.range ctx).lower t), 1⟩

private theorem trimMark_rel {n : Operand k} {xs : Vector Word k} {b out : Buffer}
    (cap : out.capacity = b.capacity)
    (len : out.data.size + (n.read xs).val = b.data.size) :
    (trimMark n).Rel xs (tags b) (tags out) := by
  intro ctx v valid t fit
  have bound := (n.range_valid valid).1
  have := b.fits
  simp only [tags, cap] at fit ⊢
  refine ⟨_, rfl, ?_⟩
  generalize (n.range ctx).lower = e at bound ⊢
  unfold freed
  split
  · cases fit with
    | leaf h => exact ⟨.leaf (by simp only [Endpoint.eval] at bound; omega), Nat.le_refl _⟩
  · cases fit with
    | spare h => exact ⟨.spare (by simp only [Endpoint.eval] at *; omega), Nat.zero_le _⟩
  · cases fit with
    | hole => exact ⟨.hole, Nat.zero_le _⟩
    | leaf h => exact ⟨.leaf (by omega), Nat.le_refl _⟩
    | spare h => exact ⟨.spare (by omega), Nat.zero_le _⟩
  · exact ⟨.spare (by omega), Nat.zero_le _⟩

/-- On success every pop consumes an initialized word. Both prices
    hold for every width, even when the caller knows nothing about it. -/
inductive TrimBound where
  | width | capacity

private def trimCost (n : Operand k) (bound : TrimBound) : Time k :=
  let pops := match bound with
    | .width => Form.operand n
    | .capacity => Form.capacity
  .ofForm ((Form.const 2).add pops)

private theorem trimCost_bound (n : Operand k) (bound : TrimBound)
    (xs : Vector Word k) (b : Buffer) (fit : (n.read xs).val ≤ b.data.size) :
    2 + (n.read xs).val ≤ (trimCost n bound).eval (cells b - 1) xs := by
  change _ ≤ (trimCost n bound).eval (1 + b.capacity - 1) xs
  cases bound <;> simp [trimCost]
  exact Nat.le_trans fit b.fits

private def trimFlow (n : Operand k) (bound : TrimBound) : Flow k :=
  let cost := trimCost n bound
  let ok : Effect k := { grant := .single cost, debit := cost }
  let short : Effect k := {
    grant := .single (.const 2), debit := .const 2,
    facts := { positive := [n], stable := true } }
  Flow.binaryWith ok short true (trimMark n) .same

/-- Check the initialized length before charging for the pops. Shrinking
    consumes the owner, leaving its allocation available for reuse. -/
def trim (n : Operand k) (bound : TrimBound := .width) : Body k .array patchResult :=
  show Code k Buffer patchResult.El from
    ⟨trimFlow n bound, fun xs b space gate =>
      let count := (n.read xs).val
      if fit : count ≤ b.data.size then do
        gate (2 + count)
        let out : Buffer := ⟨b.data.shrink (b.data.size - count), b.capacity, by
          rw [Array.size_shrink]; exact Nat.le_trans (Nat.min_le_right _ _) b.fits⟩
        have len : out.data.size + count = b.data.size := by
          simp only [out, Array.size_shrink]; omega
        return ⟨⟨Sum.inl out, 2 + count, 0, 2 + count, 0, 0, rfl, Nat.le_refl _,
          Nat.zero_le _, 0, Nat.zero_le _⟩,
          _, _, List.mem_cons_self,
          Path.Rel.wrap (trimMark_rel (n := n) (xs := xs) (b := b) (out := out) rfl len) [false],
          by simp [Effect.Covers, count, trimCost_bound n bound xs b fit]; exact Nat.le_refl _,
          by simp [Facts.Holds]⟩
      else do
        gate 2
        return ⟨⟨Sum.inr (Sum.inl b), 2, 0, 2, 0, 0, rfl, Nat.le_refl _,
          Nat.zero_le _, 0, Nat.zero_le _⟩,
          _, _, List.mem_cons_of_mem _ List.mem_cons_self, Path.same_rel.wrap [true, false],
          by simp [Effect.Covers]; exact Nat.le_refl _,
          by simp [Facts.Holds]; exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le fit), rfl⟩⟩⟩

variable (n : Operand k) (bound : TrimBound) (xs : Vector Word k) (b : Buffer) (space : Nat)
  (gate : Nat → Except String Unit)

theorem trim_denied {msg : String}
    (denied : gate (if (n.read xs).val ≤ b.data.size then 2 + (n.read xs).val else 2) =
      .error msg) : (trim n bound).run xs b space gate = .error msg := by
  split at denied <;> rename_i h <;> simp only [trim, h, ↓reduceDIte, denied] <;> rfl

theorem trim_short (short : b.data.size < (n.read xs).val) (allowed : gate 2 = .ok ()) :
    ∃ r, (trim n bound).run xs b space gate = .ok r ∧
      r.val.out = Sum.inr (Sum.inl b) ∧ r.val.need = 2 ∧ r.val.work = 2 ∧
      r.val.give = 0 ∧ r.val.extra = 0 ∧ r.val.peak = 0 ∧ r.val.frames = 0 := by
  simp only [trim, Nat.not_le.mpr short, ↓reduceDIte, allowed]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trim_ok (fit : (n.read xs).val ≤ b.data.size)
    (allowed : gate (2 + (n.read xs).val) = .ok ()) :
    ∃ r, (trim n bound).run xs b space gate = .ok r ∧
      r.val.need = 2 + (n.read xs).val ∧ r.val.work = 2 + (n.read xs).val ∧
      r.val.give = 0 ∧ r.val.extra = 0 ∧ r.val.peak = 0 ∧ r.val.frames = 0 ∧
      ∃ out : Buffer, r.val.out = Sum.inl out ∧ out.capacity = b.capacity ∧
        out.data.size + (n.read xs).val = b.data.size ∧
        out.capacity - out.data.size = b.capacity - b.data.size + (n.read xs).val ∧
        out.data.toList = b.data.toList.take (b.data.size - (n.read xs).val) := by
  simp only [trim, fit, ↓reduceDIte, allowed]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, ?_, ?_, Array.toList_shrink⟩
  all_goals simp only [Array.size_shrink]; have := b.fits; omega

end V.Linear.Code
