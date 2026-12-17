import Proofs.Encoder

/-! Inspect the decision and prove what changes on each path.
Run with `lake env lean examples/ProofCases.lean`. -/
namespace ProofCases
open V V.Store V.Named

def record := vproc "record" from include_str "lib/record.vlib"

#v_cases record

/-- A private helper writes the sample. Only a refusal increments
the caller's wrapping counter. -/
def Records (dst : Buffer) (misses : Saved) (sample : Word) (free : Nat)
    (out : Buffer) (count : Saved) : Prop :=
  if dst.required 1 ≤ free then
    out.data = dst.data ++ [sample] ∧ count = misses
  else
    out = dst ∧ count.value = misses.value + 1

def records : record.api.Law := fun (dst, misses, sample, _) free (out, count, _) =>
  Records dst misses sample free out count

theorem recorded : record.api.certifies records record.provider := by
  apply record.certify
  rintro ⟨(b : Buffer), (m : Saved), (v : Word), _⟩ s
  v_cases
  apply b.reserve_cases 1 s
  · intro p enough h
    obtain ⟨same, width, _⟩ := Buffer.ready_spec h
    simp [records, Records, enough, write, same, width]
  · intro small
    simp [records, Records, Nat.not_le.mpr small]

def booking := include_str "lib/booking.vlib"
def order := vproc "orderSlots" from booking
def releaseSlots := vproc "releaseSlots" from booking

#v_cases order
#v_cases releaseSlots

/-- The width ceiling is checked before allocation, even with ample space. -/
example : order.api.certifies (fun (log, count, _) _ (out, _) =>
    8 < BitVec.toNat count → out = Sum.inr log) order.provider := by
  apply order.certify
  rintro ⟨(b : Buffer), (n : Word), _⟩ s
  v_cases
  by_cases h : n.toNat ≤ 8
  · simp [h, Nat.not_lt.mpr h]
  · simp [h]
    exact fun _ => rfl

example : releaseSlots.api.certifies (fun (ticket, _, _) _ (log, width, _) =>
    log = Pending.buf ticket ∧ Saved.value width = BitVec.ofNat 32 (Pending.width ticket))
    releaseSlots.provider := by
  apply releaseSlots.certify
  rintro ⟨(p : Pending), _, _⟩ s
  v_cases
  exact ⟨rfl, rfl⟩

end ProofCases

-- The derivations and the induction over funded resumes are in Proofs/Encoder.lean.
open V V.Store V.Named V.Library.Encoder

#v_cases finish
#v_cases advance
#check resume_cancel
#check completion
