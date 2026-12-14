import V.Linear

namespace V

/-- Cost of a successful trim. Moving by zero skips the copy loop. -/
def TrimEnd.price (side : TrimEnd) (len count : Nat) : Nat :=
  match side with
  | .back => 2 + count
  | .front => if count = 0 then 2 else 2 + count + 2 * (len - count)

def TrimEnd.kept (side : TrimEnd) (a : Array Word) (count : Nat) : List Word :=
  match side with
  | .back => a.toList.take (a.size - count)
  | .front => a.toList.drop count

namespace Linear.Code
open Owned

variable {k : Nat}

/-- Words before i are already in place. Copy
    forward so a store cannot overwrite a future source, then pop the tail. -/
private def compact (a : Array Word) (count i : Nat) :
    (left : Nat) → count + i + left = a.size → Array Word
  | 0, _ => a.shrink i
  | left + 1, h =>
    compact (a.set i a[count + i] (by omega)) count (i + 1) left
      (by rw [Array.size_set]; omega)

private theorem compact_spec (a : Array Word) (count i left : Nat)
    (h : count + i + left = a.size) :
    (compact a count i left h).toList =
      a.toList.take i ++ a.toList.drop (count + i) := by
  induction left generalizing a i with
  | zero => simp [compact, show count + i = a.size by omega]
  | succ left ih =>
    have src : count + i < a.toList.length := by simp; omega
    have dst : i < (a.set i a[count + i] (by omega)).toList.length := by simp; omega
    rw [compact, ih, List.take_succ_eq_append_getElem dst,
      Array.getElem_toList, Array.getElem_set_self, Array.toList_set,
      List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (by omega),
      List.drop_eq_getElem_cons src, Array.getElem_toList, List.append_assoc]
    rfl

private def trimData (side : TrimEnd) (a : Array Word) (count : Nat)
    (fit : count ≤ a.size) : Array Word :=
  match side with
  | .back => a.shrink (a.size - count)
  | .front => if count = 0 then a else compact a count 0 (a.size - count) (by omega)

private theorem trimData_spec (side : TrimEnd) (a : Array Word) (count : Nat)
    (fit : count ≤ a.size) :
    (trimData side a count fit).toList = side.kept a count := by
  cases side with
  | back => exact Array.toList_shrink
  | front => by_cases zero : count = 0 <;> simp [trimData, zero, compact_spec, TrimEnd.kept]

private theorem trimData_size (side : TrimEnd) (a : Array Word) (count : Nat)
    (fit : count ≤ a.size) :
    (trimData side a count fit).size + count = a.size := by
  rw [← Array.length_toList, trimData_spec]
  cases side <;> simp [TrimEnd.kept] <;> omega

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

/-- For positive front trims, moving each survivor and popping the tail
    costs twice the length minus the count, plus two. Use capacity as an
    upper bound and subtract literal counts down to a zero constant. -/
private def trimCost (n : Operand k) (side : TrimEnd) (bound : TrimBound) : Time k :=
  match side with
  | .back =>
    let pops := match bound with
      | .width => Form.operand n
      | .capacity => Form.capacity
    .ofForm ((Form.const 2).add pops)
  | .front => match n with
    | .lit x => if x.val = 0 then .const 2 else .poly (2 - x.val) 2 0
    | .param _ => .poly 2 2 0

private theorem trimCost_bound (n : Operand k) (side : TrimEnd) (bound : TrimBound)
    (xs : Vector Word k) (b : Buffer) (fit : (n.read xs).val ≤ b.data.size) :
    side.price b.data.size (n.read xs).val ≤ (trimCost n side bound).eval (cells b - 1) xs := by
  change _ ≤ (trimCost n side bound).eval (1 + b.capacity - 1) xs
  have := b.fits
  cases side with
  | back =>
    cases bound <;> simp [trimCost, TrimEnd.price]
    exact Nat.le_trans fit b.fits
  | front =>
    by_cases zero : (n.read xs).val = 0 <;> cases n <;>
      simp [trimCost, TrimEnd.price, Operand.read] at zero fit ⊢ <;> simp [zero] <;> omega

private def trimFlow (n : Operand k) (side : TrimEnd) (bound : TrimBound) : Flow k :=
  let cost := trimCost n side bound
  let ok : Effect k := { grant := .single cost, debit := cost }
  let short : Effect k := {
    grant := .single (.const 2), debit := .const 2,
    facts := { positive := [n], stable := true } }
  Flow.binaryWith ok short true (trimMark n) .same

/-- Check the initialized length and charge before any store or pop.
    Both ends leave the allocation available for reuse. -/
def trim (n : Operand k) (side : TrimEnd := .back) (bound : TrimBound := .width) :
    Body k .array patchResult :=
  show Code k Buffer patchResult.El from
    ⟨trimFlow n side bound, fun xs b space gate =>
      let count := (n.read xs).val
      if fit : count ≤ b.data.size then do
        let cost := side.price b.data.size count
        gate cost
        have len := trimData_size side b.data count fit
        let out : Buffer := ⟨trimData side b.data count fit, b.capacity, by
          have := b.fits; omega⟩
        return ⟨⟨Sum.inl out, cost, 0, cost, 0, 0, rfl, Nat.le_refl _,
          Nat.zero_le _, 0, Nat.zero_le _⟩,
          _, _, List.mem_cons_self,
          Path.Rel.wrap (trimMark_rel (n := n) (xs := xs) (b := b) (out := out) rfl len) [false],
          by simp [Effect.Covers, trimCost_bound n side bound xs b fit, cost, count]; exact Nat.le_refl _,
          by simp [Facts.Holds]⟩
      else do
        gate 2
        return ⟨⟨Sum.inr (Sum.inl b), 2, 0, 2, 0, 0, rfl, Nat.le_refl _,
          Nat.zero_le _, 0, Nat.zero_le _⟩,
          _, _, List.mem_cons_of_mem _ List.mem_cons_self, Path.same_rel.wrap [true, false],
          by simp [Effect.Covers]; exact Nat.le_refl _,
          by simp [Facts.Holds]; exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le fit), rfl⟩⟩⟩

variable (n : Operand k) (side : TrimEnd) (bound : TrimBound) (xs : Vector Word k) (b : Buffer) (space : Nat)
  (gate : Nat → Except String Unit)

theorem trim_denied {msg : String}
    (denied : gate (if (n.read xs).val ≤ b.data.size then
      side.price b.data.size (n.read xs).val else 2) = .error msg) : (trim n side bound).run xs b space gate = .error msg := by
  split at denied <;> rename_i h <;> simp only [trim, h, ↓reduceDIte, denied] <;> rfl

theorem trim_short (short : b.data.size < (n.read xs).val) (allowed : gate 2 = .ok ()) :
    ∃ r, (trim n side bound).run xs b space gate = .ok r ∧
      r.val.out = Sum.inr (Sum.inl b) ∧ r.val.need = 2 ∧ r.val.work = 2 ∧
      r.val.give = 0 ∧ r.val.extra = 0 ∧ r.val.peak = 0 ∧ r.val.frames = 0 := by
  simp only [trim, Nat.not_le.mpr short, ↓reduceDIte, allowed]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trim_ok (fit : (n.read xs).val ≤ b.data.size)
    (allowed : gate (side.price b.data.size (n.read xs).val) = .ok ()) :
    ∃ r, (trim n side bound).run xs b space gate = .ok r ∧
      r.val.need = side.price b.data.size (n.read xs).val ∧
      r.val.work = side.price b.data.size (n.read xs).val ∧
      r.val.give = 0 ∧ r.val.extra = 0 ∧ r.val.peak = 0 ∧ r.val.frames = 0 ∧
      ∃ out : Buffer, r.val.out = Sum.inl out ∧ out.capacity = b.capacity ∧
        out.data.size + (n.read xs).val = b.data.size ∧
        out.capacity - out.data.size = b.capacity - b.data.size + (n.read xs).val ∧
        out.data.toList = side.kept b.data (n.read xs).val := by
  simp only [trim, fit, ↓reduceDIte, allowed]
  have len := trimData_size side b.data (n.read xs).val fit
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, len, ?_, trimData_spec _ _ _ fit⟩
  dsimp only
  have := b.fits
  omega

end Linear.Code
end V
