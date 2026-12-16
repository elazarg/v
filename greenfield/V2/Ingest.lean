import V2.Store
import V2.Admission

/-!
# Ingest a sample, release the decoder and retry on refusal

The log is the left owner of a pair. The right owner holds the packet ID
until the log accepts its sample. A separate decoder buffer can be released
before the first call or between that call and the retry. The two programs
have different observable allocation decisions.
-/
namespace V2.Ingest

open Store

abbrev Pair := Buffer × Buffer
abbrev WithDecoder := Pair × Buffer
abbrev Command := Prog Store.Op

local infixr:55 " ⟶ " => Prog.seq

/-- The append helper checks the loan price before the sample test.
At nonzero input the ticket prepays the write. On refusal the two
reservation steps and the test are the entire debit of this helper. -/
def appendReading (sample : Word) : Command Buffer (Sum Buffer Buffer) :=
  .prim (.loanGate 5) ⟶ .tick 1 ⟶
    if sample = 0 then .tick 2 ⟶ .inl
    else .prim (.reserve 1) ⟶ .branch (.prim (.fill sample) ⟶ .tick 1 ⟶ .inl) .inr

/-- Charge the argument read and the dispatch of the borrowed edit. -/
def tryReading (sample : Word) : Command Buffer (Sum Buffer Buffer) :=
  .tick 1 ⟶ .call (appendReading sample)

/-- Focus on the log, then pay for the match. Only success takes the
second focus, the trim and the match on its result. -/
def submitReading (sample : Word) : Command Pair Pair :=
  .tick 1 ⟶ .first (.call (tryReading sample)) ⟶ .tick 1 ⟶ .dist ⟶
    .branch (.tick 1 ⟶ .second (.prim .trim) ⟶ .tick 1) .skip

/-- The zero-valued heartbeat still has to fund the relay's entire
loan, including the possible copy if the log is full. The seven ticks
around its child cover initialization, argument, dispatch, bind and return. -/
def heartbeat : Command Buffer Buffer :=
  .prim (.loanGate (5 + 7)) ⟶ .tick 2 ⟶ .tick 1 ⟶ .call (appendReading 0) ⟶
    .branch (.tick 1 ⟶ .tick 2) (.tick 1)

def setup : Command Unit WithDecoder :=
  .prim .newBuffer ⟶ .prim (.push 11) ⟶ .prim (.push 23) ⟶
    .unit ⟶ .second (.prim .newBuffer ⟶ .prim (.push 42)) ⟶
    .unit ⟶ .second (.prim .newBuffer ⟶ .prim (.push 99))

def stillPending : Command Pair (Sum Pair Pair) :=
  .swap ⟶ .first (.prim (.testLen 1)) ⟶ .dist ⟶ .branch (.swap ⟶ .inl) (.swap ⟶ .inr)

def discardDecode : Command WithDecoder Pair :=
  .second (.prim .drop) ⟶ .ununit

def submit : Command Pair Pair := .call (submitReading 31)

def attempt (early : Bool) : Command WithDecoder Pair :=
  if early then
    discardDecode ⟶ submit ⟶ stillPending ⟶ .branch submit .skip
  else
    .first submit ⟶ .first stillPending ⟶ .dist ⟶ .branch (discardDecode ⟶ submit) discardDecode

def process (early : Bool) : Command Unit Pair :=
  setup ⟶ attempt early ⟶ .first (.call heartbeat)

def cleanup : Command Pair Unit := .second (.prim .drop) ⟶ .ununit ⟶ .prim .drop

def program (early : Bool) : Command Unit Unit := process early ⟶ cleanup

/-- Observe the arrays immediately before cleanup. Price both drops as
part of the closed program. Check Usage.Fits before accepting this prediction. -/
def run (cells : Nat) (early : Bool := false) : Pair × Usage :=
  let before := (process early).run sem () cells
  let after := cleanup.run sem before.1 (before.2.cells.remaining cells)
  (before.1, before.2.seq after.2)

theorem program_usage (cells : Nat) (early : Bool) :
    ((program early).run sem () cells).2 = (run cells early).2 := rfl

def unserved : Pair := (Buffer.ofList [11, 23], Buffer.ofList [42])
def served : Pair := (⟨[11, 23, 31], 4, by decide⟩, ⟨[], 1, by decide⟩)

/-- A closed receipt returns all cells and frames. -/
def cost (draw work peak : Nat) : Usage :=
  ⟨⟨draw, work⟩, ⟨peak, 0⟩, ⟨3, 0⟩⟩

theorem submit_done (s : Nat) (hs : 4 ≤ s) :
    submit.run sem unserved s =
      (served, ⟨⟨18, 18⟩, ⟨4, 2⟩, ⟨3, 0⟩⟩) := by
  simp [submit, submitReading, tryReading, appendReading, Prog.run, Prog.thenRun,
    Prog.second, sem, Usage.tick, Demand.zero, Demand.remaining, Buffer.reserve, Buffer.reserveUsage,
    unserved, Buffer.ofList, hs, Pending.finishUsage, Pending.finish, trim, served,
    Usage.seq, Usage.invoke, Demand.ofGate, Demand.seq, Buffer.spare, Usage.zero]

def initial : WithDecoder := (unserved, Buffer.ofList [99])

theorem setup_result (s : Nat) :
    setup.run sem () s = (initial, ⟨⟨12, 12⟩, ⟨7, 7⟩, .zero⟩) := by
  simp [setup, Prog.run, Prog.thenRun, Prog.second, sem]
  decide +kernel

theorem ample (s : Nat) (hs : 11 ≤ s) : run s = (served, cost 46 46 11) := by
  have room : 4 ≤ Demand.remaining ⟨7, 7⟩ s := by simp only [Demand.remaining]; omega
  simp only [run, process, Prog.run, Prog.thenRun, setup_result, attempt, Bool.false_eq_true,
    ite_false, initial, submit_done _ room]
  simp [stillPending, discardDecode, cleanup, heartbeat, appendReading, Prog.run, Prog.thenRun, Prog.second,
    sem, served]
  decide +kernel

theorem discard_result (s : Nat) :
    discardDecode.run sem initial s = (unserved, ⟨⟨1,1⟩, ⟨0,-2⟩, .zero⟩) := by
  simp [initial, discardDecode, Prog.run, Prog.thenRun, Prog.second, sem]
  decide +kernel

theorem ample_early (s : Nat) (hs : 9 ≤ s) : run s true = (served, cost 46 46 9) := by
  have room : 4 ≤ Demand.remaining ⟨0,-2⟩ (Demand.remaining ⟨7,7⟩ s) := by
    simp only [Demand.remaining]; omega
  simp only [run, process, Prog.run, Prog.thenRun, setup_result, attempt, ite_true,
    discard_result, submit_done _ room]
  simp [stillPending, cleanup, heartbeat, appendReading, Prog.run, Prog.thenRun, Prog.second,
    sem, served]
  decide +kernel

/-- Exact conditional contract for both decoder lifetimes. The threshold
7 covers setup alone. More storage can expose a costlier success path. -/
def profile (cells : Nat) (early : Bool) : Pair × Usage :=
  if cells < 9 then (unserved, cost 48 46 7)
  else if early then (served, cost 46 46 9)
  else if cells < 11 then (served, cost 55 55 9)
  else (served, cost 46 46 11)

theorem profile_exact (cells : Nat) (early : Bool) (room : 7 ≤ cells) :
    run cells early = profile cells early := by
  by_cases ampleSpace : 11 ≤ cells
  · have nine : 9 ≤ cells := by omega
    cases early
    · simpa [profile, Nat.not_lt.mpr nine, Nat.not_lt.mpr ampleSpace] using ample cells ampleSpace
    · simpa [profile, Nat.not_lt.mpr nine] using ample_early cells nine
  have small : cells = 7 ∨ cells = 8 ∨ cells = 9 ∨ cells = 10 := by omega
  rcases small with rfl|rfl|rfl|rfl <;> cases early <;> decide +kernel

theorem setup_peak (cells : Nat) (early : Bool) : 7 ≤ (run cells early).2.cells.peak := by
  simp only [run, process, Prog.run, Prog.thenRun, setup_result, Usage.seq, Demand.seq]
  omega

/-- Exact admission for every opening draw, pool capacity and stack budget.
This refers to the gate-by-gate core interpreter including final cleanup. -/
theorem admitted_iff (b : Budget) (early : Bool) :
    (∃ out, (program early).admit sem () b = some out) ↔
      7 ≤ b.cells ∧ 3 ≤ b.frames ∧ (profile b.cells early).2.steps.peak ≤ b.steps := by
  simp only [Prog.admit_iff Store.valid, exists_eq_left', program_usage]
  by_cases enough : 7 ≤ b.cells
  · rw [profile_exact _ _ enough]
    unfold profile
    split <;> (try split) <;> (try split) <;> simp only [cost, Usage.Fits] <;> omega
  · have := setup_peak b.cells early
    unfold Usage.Fits
    omega

/-- A single opening draw funds every branch of the original client. -/
theorem static_admission (cells : Nat) (room : 7 ≤ cells) :
    ∃ out, (program false).admit sem () ⟨55, cells, 3⟩ = some out := by
  rw [admitted_iff]
  refine ⟨room, Nat.le_refl _, ?_⟩
  simp only [profile, Bool.false_eq_true, ite_false]
  split <;> (try split) <;> decide

end V2.Ingest
