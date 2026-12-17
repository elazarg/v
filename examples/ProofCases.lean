import V.Proof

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
    simp [records, Records, Nat.not_le.mpr small, Scalar.Bin.eval]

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

def encoder := include_str "lib/segmented-delta.vlib"
def finish := vproc "finish" from encoder
def advance := vproc "advance" from encoder
abbrev Job := Sum (Buffer × Saved × Saved) Buffer
def current : Job → Buffer := Sum.elim Prod.fst id

#v_cases finish

/-- The active state carries a cursor. Both states return the whole
current buffer to the caller on cancellation. -/
def recovers : finish.api.Law := fun (job, _) _ (out, _) =>
  out = current job

theorem recovered : finish.api.certifies recovers finish.provider := by
  apply finish.certify
  rintro ⟨(job : Job), _⟩ s
  v_cases
  cases job <;> rfl

def extent (b : Buffer) := (b.data.length, b.cap)

theorem extent_edit (f : Loan.Func) (b : Buffer) (readers : List (List Word)) (args : List Word) :
    extent (editBuffer f b readers args).2 = extent b :=
  Prod.ext (f.length ..) rfl

def preserves : advance.api.Law := fun (job, _, _) _ (next, _) =>
  extent (current next) = extent (current job)

/-- Inspect the full update with `#v_cases advance`. Its loan can
change data but carries its own proof that length stays fixed. -/
theorem preserved : advance.api.certifies preserves advance.provider := by
  apply advance.certify
  rintro ⟨(job : Job), (reset : Word), _⟩ s
  v_cases
  cases job
  · simp only [Sum.elim_inl]
    split
    · rfl
    · split <;> exact extent_edit ..
  · rfl

theorem resume_cancel {job next : Job} {reset : Word} {s t : Nat} {out : Buffer}
    (step : advance.output (job, reset, ()) s = (next, ()))
    (stop : finish.output (next, ()) t = (out, ())) :
    extent out = extent (current job) := by
  have h : out = current next := finish.satisfies_of_eq recovered stop
  rw [h]
  exact advance.satisfies_of_eq preserved step

end ProofCases
