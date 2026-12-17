import V.Proof

/-! A countdown for the segmented encoder, with a fresh quote for each
turn. The law concerns progress and storage, independently of the words
written by the encoder's in-place helper. -/
namespace V.Library.Encoder
open Named Static Store

def source := include_str "../examples/lib/segmented-delta.vlib"
abbrev handle := Kind.sealed "Encoder" (.sum (.pair .buffer (.pair .saved .saved)) .buffer)
abbrev Job := Sum (Buffer × Saved × Saved) Buffer

def start : Export source "start" [("data", .buffer)] [("job", handle)] :=
  vproc "start" from source
def advance : Export source "advance" [("job", handle), ("reset", .word)] [("job", handle)] :=
  vproc "advance" from source
def finish : Export source "finish" [("job", handle)] [("job", .buffer)] :=
  vproc "finish" from source

def resume : Next handle := ⟨advance.api, rfl⟩
def cancel : Next handle := ⟨finish.api, rfl⟩

theorem published :
    embeddedMethod source handle .resume = some resume ∧
    embeddedMethod source handle .cancel = some cancel := by
  constructor <;> kernel_rfl

def current : Job → Buffer := Sum.elim Prod.fst id
def extent (b : Buffer) := (b.data.length, b.cap)

/-- An active cursor needs at least one turn to signal completion, even
on an empty buffer. In V the length used by the guard is a word. -/
def turns : Job → Nat :=
  Sum.elim (fun state =>
    max 1 ((BitVec.ofNat 32 state.1.data.length).toNat - state.2.1.value.toNat)) (fun _ => 0)

def initial (b : Buffer) : Job := .inl (b, ⟨0⟩, ⟨0⟩)
def starts : start.api.Law := fun input _ out => out.1 = initial input.1

theorem started : start.api.certifies starts start.provider := by
  apply start.certify
  rintro ⟨(b : Buffer), _⟩ s
  v_cases
  rfl

def recovers : finish.api.Law := fun (job, _) _ (out, _) => out = current job

theorem recovered : finish.api.certifies recovers finish.provider := by
  apply finish.certify
  rintro ⟨(job : Job), _⟩ s
  v_cases
  cases job <;> rfl

def Step (job next : Job) : Prop :=
  extent (current next) = extent (current job) ∧ turns next = turns job - 1

def progress : advance.api.Law := fun (job, _, _) _ (next, _) => Step job next

theorem extent_edit (f : Loan.Func) (b : Buffer) (readers : List (List Word)) (args : List Word) :
    extent (editBuffer f b readers args).2 = extent b :=
  Prod.ext (f.length ..) rfl

theorem certified : advance.api.certifies progress advance.provider := by
  apply advance.certify
  rintro ⟨(job : Job), (reset : Word), _⟩ s
  v_cases
  cases job
  · rename_i state
    simp only [Sum.elim_inl, progress, Step]
    split
    · rename_i h
      rw [BitVec.lt_def] at h
      have inc : (state.2.1.value + 1#32).toNat = state.2.1.value.toNat + 1 := by
        apply BitVec.toNat_add_of_lt
        exact Nat.lt_of_le_of_lt h (BitVec.isLt _)
      split <;> rename_i k
      all_goals
        refine ⟨extent_edit .., ?_⟩
        simp only [turns, Sum.elim_inl, Sum.elim_inr, Proof.edit_length, BitVec.lt_def, inc] at k ⊢
        omega
    · rename_i h
      refine ⟨rfl, ?_⟩
      simp only [turns, Sum.elim_inl, Sum.elim_inr, BitVec.lt_def] at h ⊢
      omega
  · exact ⟨rfl, rfl⟩

theorem resume_cancel {job next : Job} {reset : Word} {s t : Nat} {out : Buffer}
    (step : advance.output (job, reset, ()) s = (next, ()))
    (stop : finish.output (next, ()) t = (out, ())) :
    extent out = extent (current job) := by
  have h : out = current next := finish.satisfies_of_eq recovered stop
  rw [h]
  exact (show Step job next from advance.satisfies_of_eq certified step).1

/-- A client can rely on the countdown with any certified provider. -/
theorem funded {p : Procedure} (ok : advance.api.accepts p = true)
    (cert : advance.api.certifies progress p) (job : Job) (args : resume.Words)
    (b : Budget) (paid : Next.Within (resume.budget job) b) :
    let f := advance.api.bind p ok
    let r := resume.run f job args b.cells
    resume.dispatch f job args b = some r ∧ resume.Receipt job args b.cells r ∧
      Step job r.1.1 :=
  resume.dispatch_certified ok cert job args b paid

/-- Each step obtains a fresh quote on the current owner. The reset
words are arbitrary. -/
theorem countdown {p : Procedure} (ok : advance.api.accepts p = true)
    (cert : advance.api.certifies progress p) (job : Job) (inputs : List resume.Words) :
    ∃ last : Job, resume.dispatchAll rfl (advance.api.bind p ok) job inputs = some last ∧
      extent (current last) = extent (current job) ∧ turns last = turns job - inputs.length := by
  let inv (i : Nat) (h : Job) :=
    extent (current h) = extent (current job) ∧ turns h = turns job - i
  refine resume.dispatchAll_induct rfl ok cert inv ?_ job ⟨rfl, rfl⟩ inputs
  intro i h ws r ih _ law
  change Step h r.1.1 at law
  change inv (i + 1) r.1.1
  exact ⟨law.1.trans ih.1, by rw [law.2, ih.2, Nat.sub_sub]⟩

theorem complete_iff (job : Job) : (∃ b, job = .inr b) ↔ turns job = 0 := by
  cases job <;> simp [turns]

/-- The input length in the V test is reduced modulo 2^32. A zero
length still needs one resume to leave the active branch. -/
theorem completion {p : Procedure} (ok : advance.api.accepts p = true)
    (cert : advance.api.certifies progress p) (b : Buffer) (s : Nat)
    (inputs : List resume.Words) :
    ∃ last : Job, resume.dispatchAll rfl (advance.api.bind p ok)
        (start.output (b, ()) s).1 inputs = some last ∧
      extent (current last) = extent b ∧
      ((∃ out, last = .inr out) ↔ max 1 (b.data.length % 2^32) ≤ inputs.length) := by
  have first : (start.output (b, ()) s).1 = initial b := start.satisfies started (b, ()) s
  rw [first]
  obtain ⟨last, done, len, count⟩ := countdown ok cert (initial b) inputs
  refine ⟨last, done, len, ?_⟩
  rw [complete_iff, count, Nat.sub_eq_zero_iff_le]
  rfl

end V.Library.Encoder
