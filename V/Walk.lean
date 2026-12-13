import V.Owned

namespace V.Owned

/-- A suspended walk owns the buffer, one cell for the next position,
    and enough credit to release that cell at any yield. -/
structure Walk where
  private mk ::
  buf : Buffer
  pos : Nat
  bound : pos ≤ buf.data.size

instance : Footprint Walk where
  cells w := cells w.buf + 1
  held _ := 1

namespace Walk

/-- Refusal returns the original owner and refunds the cleanup credit. -/
def start (b : Buffer) (space : Nat) : Receipt b (Walk ⊕ Buffer) space :=
  if fits : 1 ≤ space then
    ⟨.inl ⟨b, 0, Nat.zero_le _⟩, 2, 0, 1, 1, 0, rfl, Nat.le_refl _, fits, 0, Nat.zero_le _⟩
  else
    ⟨.inr b, 2, 1, 1, 0, 0, rfl, Nat.le_refl _, Nat.zero_le _, 0, Nat.zero_le _⟩

/-- Test, load, edit, store and increment. Even the last store yields.
    A subsequent end test releases the position using the held credit. -/
def advance (w : Walk) (edit : Word → Word) (cost space : Nat) :
    Receipt w (Walk ⊕ Buffer) space :=
  if live : w.pos < w.buf.data.size then
    let buf := w.buf.write w.pos (edit w.buf.data[w.pos]) live
    ⟨.inl ⟨buf, w.pos + 1, by simpa [buf, Buffer.write] using Nat.succ_le_of_lt live⟩,
      4 + cost, 0, 4 + cost, 0, 0, rfl, Nat.le_refl _, Nat.zero_le _, 0, Nat.zero_le _⟩
  else
    ⟨.inr w.buf, 1, 0, 2, 0, 0, rfl, Nat.le_succ _, Nat.zero_le _, 0, Nat.zero_le _⟩

/-- Cancellation keeps all edits already made. It never reads the suffix. -/
def cancel (w : Walk) (space : Nat) : Receipt w Buffer space :=
  ⟨w.buf, 0, 0, 1, 0, 0, rfl, Nat.le_succ _, Nat.zero_le _, 0, Nat.zero_le _⟩

theorem start_spec (b : Buffer) (space : Nat) :
    let r := start b space
    r.need = 2 ∧ r.work = 1 ∧ r.frames = 0 ∧
    if 1 ≤ space then
      r.peak = 1 ∧ r.give = 0 ∧
      ∃ w, r.out = .inl w ∧ w.buf = b ∧ w.pos = 0 ∧ held w = 1
    else
      r.peak = 0 ∧ r.give = 1 ∧ r.out = .inr b := by
  by_cases fits : 1 ≤ space <;> simp [start, fits, held]

/-- No liquid fuel, space or stack is required, including when the position
    is already at the end. The entire retained credit pays for cleanup. -/
theorem cancel_spec (w : Walk) (space : Nat) :
    let r := w.cancel space
    r.out = w.buf ∧ r.need = 0 ∧ r.give = 0 ∧ r.work = held w ∧
      r.peak = 0 ∧ r.frames = 0 ∧ cells r.out + 1 = cells w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each resume either decreases the remaining length by one or closes
    the walk. The edit and its price can change between resumptions. -/
theorem advance_spec (w : Walk) (edit : Word → Word) (cost space : Nat) :
    let r := w.advance edit cost space
    r.give = 0 ∧ r.peak = 0 ∧ r.frames = 0 ∧
    if live : w.pos < w.buf.data.size then
      r.need = 4 + cost ∧ r.work = 4 + cost ∧
      ∃ v, r.out = .inl v ∧ v.pos = w.pos + 1 ∧
        v.buf = w.buf.write w.pos (edit w.buf.data[w.pos]) live ∧
        v.buf.data.size - v.pos + 1 = w.buf.data.size - w.pos
    else
      w.pos = w.buf.data.size ∧ r.out = .inr w.buf ∧ r.need = 1 ∧ r.work = 2 := by
  by_cases live : w.pos < w.buf.data.size
  · simp [advance, live, Buffer.write]
    omega
  · have := w.bound
    simp [advance, show w.pos = w.buf.data.size by omega]

/-- For a fixed edit, after any number of successful writes, including
    zero and the full length, cancellation returns the mapped prefix and
    the original suffix. Repeated resumes here use zero spare cells. -/
theorem prefix_spec (b : Buffer) (edit : Word → Word) (cost space n : Nat)
    (fits : 1 ≤ space) (bound : n ≤ b.data.size) :
    ∃ w, Nat.repeat (Sum.elim (fun w : Walk => (w.advance edit cost 0).out) Sum.inr)
        n (start b space).out = .inl w ∧
      w.pos = n ∧ w.buf.capacity = b.capacity ∧ w.buf.data.size = b.data.size ∧
      (w.cancel 0).out.data.toList =
        (b.data.toList.take n).map edit ++ b.data.toList.drop n := by
  induction n with
  | zero => simp [Nat.repeat, start, fits, cancel]
  | succ n ih =>
    obtain ⟨w, eq, pos, cap, size, data⟩ := ih (by omega)
    have live : w.pos < w.buf.data.size := by omega
    have step := advance_spec w edit cost 0
    simp only [live, ↓reduceDIte] at step
    obtain ⟨_, _, _, _, _, v, out, next, write, _⟩ := step
    rw [Nat.repeat, eq, Sum.elim_inl, out]
    refine ⟨v, rfl, by omega, by rw [write]; exact cap, by simp [write, Buffer.write, size], ?_⟩
    have h : n < b.data.toList.length := by simpa using Nat.lt_of_succ_le bound
    change w.buf.data.toList = _ at data
    rw [List.drop_eq_getElem_cons h] at data
    have len : ((b.data.toList.take n).map edit).length = w.pos := by
      rw [List.length_map, List.length_take, Nat.min_eq_left (by omega), pos]
    have head : w.buf.data[w.pos] = b.data.toList[n] := by
      rw [← Array.getElem_toList (by simpa using live)]
      simp only [data, List.getElem_append_right (Nat.le_of_eq len), len, Nat.sub_self,
        List.getElem_cons_zero]
    change v.buf.data.toList = _
    rw [write, head, List.take_succ_eq_append_getElem h]
    rw [Buffer.write, Array.toList_set, data, List.set_append_right _ _ (Nat.le_of_eq len), len]
    simp [List.append_assoc]

/-- The end test after the last yield returns the fully edited owner. -/
theorem complete (b : Buffer) (edit : Word → Word) (cost space : Nat) (fits : 1 ≤ space) :
    ∃ out, Nat.repeat (Sum.elim (fun w : Walk => (w.advance edit cost 0).out) Sum.inr)
        (b.data.size + 1) (start b space).out = .inr out ∧
      out.capacity = b.capacity ∧ out.data.toList = b.data.toList.map edit := by
  obtain ⟨w, eq, pos, cap, size, data⟩ :=
    prefix_spec b edit cost space b.data.size fits (Nat.le_refl _)
  rw [Nat.repeat, eq, Sum.elim_inl]
  refine ⟨w.buf, by simp [advance, pos, size], cap, ?_⟩
  have len : b.data.toList.length ≤ b.data.size := by simp
  rw [List.take_of_length_le len, List.drop_of_length_le len, List.append_nil] at data
  exact data

end Walk
end V.Owned
