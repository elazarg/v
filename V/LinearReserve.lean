import V.Linear

namespace V.Linear.Code
open Owned

variable {k : Nat}

/-- Lower bounds become postconditions. An upper bound is needed to
    exclude a growth or refusal edge for a subsequent request. -/
private def guaranteed : Operand k → Nat
  | .lit w => w.val
  | .param _ => 0

private theorem guaranteed_le (count : Operand k) (args : Vector Word k) :
    guaranteed count ≤ (count.read args).val := by cases count <;> simp [guaranteed, Operand.read]

private def maximum : Operand k → Nat
  | .lit w => w.val
  | .param _ => radix - 1

private theorem maximum_ge (count : Operand k) (args : Vector Word k) :
    (count.read args).val ≤ maximum count := by
  cases count with
  | lit => exact Nat.le_refl _
  | param => exact Nat.le_sub_one_of_lt (Fin.isLt _)

private def needsGrowth (n : Nat) (p : Path) : Path :=
  ⟨fun t => if n ≤ t.freeSlots then none else p.run t, p.size + 1⟩

private theorem needsGrowth_rel {n : Nat} {p : Path} {x y : Tags}
    (short : x.freeSlots < n) (h : p.Rel x y) : (needsGrowth n p).Rel x y := by
  intro t fit
  obtain ⟨out, ok, rest⟩ := h fit
  have insuff := Nat.lt_of_le_of_lt fit.freeSlots short
  exact ⟨out, by simp [needsGrowth, Nat.not_le.mpr insuff, ok], rest⟩

/-- An in-place reservation has zero peak and no copy charge. Both
    growing policies and refusal require insufficient in-place room. -/
private def reservationFlow (count : Operand k) : Flow k :=
  let c := Form.capacity
  let n := Form.operand count
  let ask := Time.ofForm ((Form.const 2).add (c.add n))
  let cheap := Time.ofForm ((Form.const 2).add n)
  let inPlace : Effect k := { grant := .single cheap, debit := cheap, facts.fits := [count] }
  let ready := fun growth => (needsGrowth (maximum count) (.reserveMark (guaranteed count)),
    { grant := .single ask, debit := ask, peak := .single (.ofForm (c.add growth)), growth,
      facts := { positive := [count], fits := [count] } : Effect k })
  let refused : Effect k := {
    grant := .single ask, debit := .const 2,
    facts := { positive := [count], refused := [count], stable := true } }
  ⟨[ready c, ready n, (needsGrowth (maximum count) (.emit [true]), refused),
    (.reserveMark (guaranteed count), inPlace)]⟩

private theorem reserve_covers (count : Operand k) (args : Vector Word k) (b : Buffer) (s : Nat) :
    (reservationFlow count).Covers args ((Owned.reserve (count.read args).val).run b s) := by
  have := b.fits
  have total : 1 + b.capacity + s - (1 + b.capacity) = s := by omega
  simp only [Owned.reserve]
  split
  · refine ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)), Path.reserveMark_rel (guaranteed_le count args),
      ?_, ?_⟩
    · simp [Effect.Covers, cells]
    · simp [Facts.Holds, room, available, cells, total] <;> omega
  · have short : (tags b).freeSlots < maximum count := by
      have := maximum_ge count args
      change b.capacity - b.data.size < _
      omega
    split
    · by_cases h : (count.read args).val ≤ b.capacity
      · refine ⟨_, _, List.mem_cons_self, needsGrowth_rel short (Path.reserveMark_rel (guaranteed_le count args)), ?_, ?_⟩
        · simp [Effect.Covers, cells] <;> omega
        · simp [Facts.Holds, room, available, cells, total]; split <;> omega
      · refine ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, needsGrowth_rel short (Path.reserveMark_rel (guaranteed_le count args)), ?_, ?_⟩
        · simp [Effect.Covers, cells] <;> omega
        · simp [Facts.Holds, room, available, cells, total]; split <;> omega
    · refine ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        needsGrowth_rel short (Path.emit_rel [true] (tags b)), ?_, ?_⟩
      · simp [Effect.Covers, cells] <;> omega
      · simp [Facts.Holds, room, available, cells, total]; split <;> omega

def reserve (count : Operand k) : Code k Buffer reservation.El :=
  let acquire : Code k Buffer Reservation :=
    ⟨reservationFlow count, fun args b space gate => do
      let u := (Owned.reserve (count.read args).val).run b space
      gate u.need
      return ⟨u, reserve_covers count args b space⟩⟩
  acquire.seq (branch left (left.seq right))

def fill (value : Operand k) : Code k Pending Buffer :=
  ⟨.one .any, fun args p s _ => .ok ⟨(Owned.finish (value.read args)).run p s,
    ⟨_, _, List.mem_cons_self, Path.any_rel, by simp [Effect.Covers, Owned.finish, cells], by simp [Facts.Holds]⟩⟩⟩

def cancel : Code k Pending Buffer :=
  ⟨.one .same, fun _ p s _ => .ok ⟨Owned.cancel.run p s,
    ⟨_, _, List.mem_cons_self, Path.cancelMark_rel p s, by simp [Effect.Covers, Owned.cancel, cells], by simp [Facts.Holds]⟩⟩⟩

end V.Linear.Code
