import V.LinearPath
import V.Walk

namespace V.Owned

/-- Expose a particular buffer's room, including both its spare capacity
    and the allocation it can afford while its old storage is still live. -/
theorem reserve_ready_iff (b : Buffer) (count space : Nat) :
    (∃ p, ((reserve count).run b space).out = .inl p) ↔
    count ≤ Linear.available b (cells b + space) := by
  have := b.fits
  by_cases spare : b.data.size + count ≤ b.capacity
  · simp [Linear.available, reserve, spare, cells]; omega
  · by_cases fit : max (b.data.size + count) (2*b.capacity) ≤ space
    · simp [Linear.available, reserve, spare, fit, cells]; split <;> omega
    · simp [Linear.available, reserve, spare, fit, cells]; split <;> omega

/-- The owner remains unchanged. Quantify over free space, not over credits.
    The caller still has to fund the primitive and any wrapper. -/
theorem reserve_at_any_space_iff (b : Buffer) (count : Nat) :
    (∀ free, ∃ p, ((reserve count).run b free).out = .inl p) ↔ count ≤ b.capacity - b.data.size := by
  constructor
  · intro ready
    have h := (reserve_ready_iff b count 0).mp (ready 0)
    simpa [Linear.available, cells] using h
  · intro spare free
    apply (reserve_ready_iff b count free).mpr
    exact Nat.le_trans spare (Nat.le_max_left _ _)

/-- Once an acquisition succeeds, cancellation retains enough space for
    any equal or smaller request on that owner, even with no free pool cells. -/
theorem retry_after_cancel (b : Buffer) (count space : Nat) (p : Pending)
    (ready : ((reserve count).run b space).out = .inl p) :
    let returned := (cancel.run p 0).out
    returned.data = b.data ∧
    count ≤ returned.capacity - returned.data.size ∧
    ∀ n ≤ count, ∀ free, ∃ next, ((reserve n).run returned free).out = .inl next ∧
      ((reserve n).run returned free).peak = 0 ∧ ((reserve n).run returned free).need = 2 + n := by
  have spec := reserve_spec b count space
  simp only [ready] at spec
  have data := spec.2.1
  have cap := spec.2.2.2.1
  have room : (cancel.run p 0).out.data.size + count ≤ (cancel.run p 0).out.capacity := by
    rw [data, cap]
    split <;> omega
  refine ⟨data, by omega, ?_⟩
  intro n hn free
  have fit := Nat.le_trans (Nat.add_le_add_left hn (cancel.run p 0).out.data.size) room
  simp [reserve, fit]

/-- Even when the edit depends on the latest command, another forward
    step cannot change an already visited slot. Compare what a caller
    would observe by cancelling immediately before or after that step. -/
theorem Walk.visited_stable (w : Walk) (edit : Word → Word) (cost space i : Nat)
    (past : i < w.pos) :
    let out := Sum.elim (fun next : Walk => (next.cancel 0).out) id
      (w.advance edit cost space).out
    out.data[i]? = (w.cancel 0).out.data[i]? := by
  by_cases live : w.pos < w.buf.data.size
  · simp [Walk.advance, live, Walk.cancel, Buffer.write,
          Nat.ne_of_gt past]
  · simp [Walk.advance, live, Walk.cancel]

end V.Owned
