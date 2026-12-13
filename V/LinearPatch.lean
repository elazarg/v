import V.Linear
import V.Cursor

namespace V.Linear.Code
open Owned

variable {k : Nat}

private def field (v : Operand k) : Borrow.Formula (Vector Word k) :=
  ⟨fun xs => v.read xs, 1⟩

private def patchPrice (n : Nat) : Effect k :=
  { grant := .single (.const n), debit := .const n, facts.stable := true }

variable (values : List (Operand k))

/-- Test the initialized length and return a tag for two steps. On success
    each field reads one immutable word and performs one indexed store.
    Compile the fields once, outside the gated execution. -/
def patch : Body k .array patchResult :=
  let width := values.length
  let fields := values.map field
  let cost := 2 + 2 * width
  show Code k Buffer patchResult.El from
    ⟨Flow.binaryWith (patchPrice cost) (patchPrice 2) true .same .same, fun xs b space gate =>
      if fit : width ≤ b.data.size then do
        gate cost
        have room : 0 + fields.length ≤ b.data.size := by simpa [fields] using fit
        let out := Borrow.Cursor.writeFields xs b 0 fields room
        have spec := Borrow.Cursor.writeFields_spec xs b 0 fields room
        have cap : out.capacity = b.capacity := spec.1
        have len : out.data.size = b.data.size := spec.2.1
        return ⟨⟨Sum.inl out, cost, 0, cost, 0, 0, rfl,
          by change 1 + out.capacity ≤ 1 + b.capacity + 0; simp [cap],
          Nat.zero_le _, 0, Nat.zero_le _⟩,
          _, _, List.mem_cons_self, Path.Rel.wrap (Path.same_capacity cap len) [false], by
            simp only [Effect.Covers, patchPrice]
            change _ ∧ _ ∧ _ ∧ 1 + out.capacity ≤ 1 + b.capacity + _ ∧ _
            simp [cap], by
            simp [patchPrice, Facts.Holds]
            change available b _ = available out _
            simp [available, cap, len]⟩
      else do
        gate 2
        return ⟨⟨Sum.inr (Sum.inl b), 2, 0, 2, 0, 0, rfl, Nat.le_refl _,
          Nat.zero_le _, 0, Nat.zero_le _⟩,
          _, _, List.mem_cons_of_mem _ List.mem_cons_self, Path.same_rel.wrap [true, false],
          by simp [Effect.Covers, patchPrice]; exact Nat.le_refl _,
          by simp [patchPrice, Facts.Holds]; rfl⟩⟩

variable (xs : Vector Word k) (b : Buffer) (space : Nat) (gate : Nat → Except String Unit)

theorem patch_denied {msg : String}
    (denied : gate (if values.length ≤ b.data.size then 2 + 2 * values.length else 2) =
      .error msg) : (patch values).run xs b space gate = .error msg := by
  split at denied <;> rename_i h <;> simp only [patch, h, ↓reduceDIte, denied] <;> rfl

/-- Spare capacity cannot make an uninitialized word writable. The short
    exit returns the exact original owner before any operand read. -/
theorem patch_short (short : b.data.size < values.length) (allowed : gate 2 = .ok ()) :
    ∃ r, (patch values).run xs b space gate = .ok r ∧
      r.val.out = Sum.inr (Sum.inl b) ∧ r.val.need = 2 ∧ r.val.work = 2 ∧
      r.val.give = 0 ∧ r.val.extra = 0 ∧ r.val.peak = 0 ∧ r.val.frames = 0 := by
  simp only [patch, Nat.not_le.mpr short, ↓reduceDIte, allowed]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The new prefix is in operand order and the old suffix survives. -/
theorem patch_ok (fit : values.length ≤ b.data.size)
    (allowed : gate (2 + 2 * values.length) = .ok ()) :
    ∃ r, (patch values).run xs b space gate = .ok r ∧
      r.val.need = 2 + 2 * values.length ∧ r.val.work = 2 + 2 * values.length ∧
      r.val.give = 0 ∧ r.val.extra = 0 ∧ r.val.peak = 0 ∧ r.val.frames = 0 ∧
      ∃ out : Buffer, r.val.out = Sum.inl out ∧ out.capacity = b.capacity ∧
        out.data.size = b.data.size ∧
        out.data.toList = values.map (Operand.read xs) ++ b.data.toList.drop values.length := by
  have spec := Borrow.Cursor.writeFields_spec xs b 0 (values.map field) (by simpa using fit)
  simp only [patch, fit, ↓reduceDIte, allowed]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, spec.1, spec.2.1, ?_⟩
  simpa [field, Function.comp_def] using spec.2.2

end V.Linear.Code
