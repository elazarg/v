import V.Linear

namespace V.Linear.Code
open Owned

variable {k : Nat}

/-- A successful request establishes a minimum. A previous minimum
    rules out the growth and refusal paths only if it covers this
    request's maximum. Exact aliases can meet on a symbolic endpoint. -/
private def reserveMark (n : Operand k) : Path :=
  ⟨fun ctx _ => some (.tag false (.stock (n.range ctx).lower)), 1⟩

private theorem reserveMark_rel (n : Operand k) (xs : Vector Word k) :
    (reserveMark n).Rel xs x (.tag false (.stock (.lit (n.read xs).val))) := by
  intro ctx v valid a _
  exact ⟨_, rfl, .tag (.stock (n.range_valid valid).1), Nat.zero_le _⟩

private def needsGrowth (n : Operand k) (p : Path) : Path :=
  ⟨fun ctx t => if (n.range ctx).upper.le t.freeSlots then none else p.runWith ctx t, p.size + 1⟩

private theorem needsGrowth_rel {n : Operand k} {p : Path} {b : Buffer} {xs : Vector Word k}
    (short : b.capacity - b.data.size < (n.read xs).val)
    (h : p.Rel xs (tags b) y) : (needsGrowth n p).Rel xs (tags b) y := by
  intro ctx v valid t fit
  obtain ⟨out, ok, rest⟩ := h valid fit
  have insuff : ¬ (n.range ctx).upper.le t.freeSlots := by
    intro covers
    have le := Nat.le_trans (n.range_valid valid).2 (Endpoint.le_sound covers v)
    exact (Nat.not_le_of_lt short) (Nat.le_trans le fit.freeSlots)
  exact ⟨out, by simp [needsGrowth, insuff, ok], rest⟩

/-- An in-place reservation has zero peak and no copy charge. Both
    growing policies and refusal require insufficient in-place room.
    Refusal returns the original buffer with all its observations. -/
private def reservationFlow (count : Operand k) : Flow k :=
  let c := Form.capacity
  let n := Form.operand count
  let ask := Time.ofForm ((Form.const 2).add (c.add n))
  let cheap := Time.ofForm ((Form.const 2).add n)
  let inPlace : Effect k := { grant := .single cheap, debit := cheap, facts.fits := [count] }
  let ready := fun growth => (needsGrowth count (reserveMark count),
    { grant := .single ask, debit := ask, peak := .single (.ofForm (c.add growth)), growth,
      facts := { positive := [count], fits := [count] } : Effect k })
  let refused : Effect k := {
    grant := .single ask, debit := .const 2,
    facts := { positive := [count], refused := [count], stable := true } }
  ⟨[ready c, ready n, (needsGrowth count (.push true), refused),
    (reserveMark count, inPlace)]⟩

private theorem reserve_covers (count : Operand k) (args : Vector Word k) (b : Buffer) (s : Nat) :
    (reservationFlow count).Covers args ((Owned.reserve (count.read args).val).run b s) := by
  have := b.fits
  have total : 1 + b.capacity + s - (1 + b.capacity) = s := by omega
  simp only [Owned.reserve]
  split
  · refine ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)), reserveMark_rel count args,
      ?_, ?_⟩
    · simp [Effect.Covers, cells]
    · simp [Facts.Holds, room, available, cells, total] <;> omega
  · have short : b.capacity - b.data.size < (count.read args).val := by omega
    split
    · by_cases h : (count.read args).val ≤ b.capacity
      · refine ⟨_, _, List.mem_cons_self, needsGrowth_rel short (reserveMark_rel count args), ?_, ?_⟩
        · simp [Effect.Covers, cells] <;> omega
        · simp [Facts.Holds, room, available, cells, total]; split <;> omega
      · refine ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, needsGrowth_rel short (reserveMark_rel count args), ?_, ?_⟩
        · simp [Effect.Covers, cells] <;> omega
        · simp [Facts.Holds, room, available, cells, total]; split <;> omega
    · refine ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        needsGrowth_rel short (Path.push_rel true), ?_, ?_⟩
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
