import V.SampleLog
import V.Admission

/-!
# Static admission and delivery for the retrying client

The only abstract operation is append. The other import is the local trim,
specified exactly. Concrete allocation, final drops and the imports are
linked back to the same storage primitives used by the other examples.
-/
namespace V.SampleLog
open Store

abbrev Pair := Buffer × Buffer
inductive Import : Type → Type → Type where
  | append (k : Nat) (x : Word) : Import Buffer Result
  | trim : Import Buffer Buffer

def imports : Rules Import
  | _, _, .append k x => appendSpec k x
  | _, _, .trim => ⟨fun _ _ => True, fun b _ r => r = (trim b, .tick 3)⟩

def table (f : Provider) : Link Import Op
  | _, _, .append k x => f k x
  | _, _, .trim => .prim .trim

theorem implements {f : Provider} (ok : Conforms f) :
    Implements (Prog.linked sem (table f)) imports := by
  intro A B op
  cases op with
  | append k x => exact ok k x
  | trim => exact fun _ _ _ => rfl

local infixr:55 " ⟶ " => Prog.seq

/-- The successful first append removes the scratch item. A refusal retries
once without touching the sibling. Each focus and match costs one tick. -/
def submit : Prog Import Pair Pair :=
  .call (.tick 1 ⟶ .first (.prim (.append 4 52)) ⟶ .tick 1 ⟶ .dist ⟶
    .branch (.tick 2 ⟶ .second (.prim .trim))
      (.tick 1 ⟶ .first (.prim (.append 1 52) ⟶ .tick 1 ⟶ .branch .skip .skip)))

def start : Pair := (.ofList [41], .ofList [9])
def delivered (count : Nat) := [41] ++ List.replicate count (52 : Word)

/-- A static promise about all implementations. Both arrays are live at
this boundary. The closing proof below needs the retained-cell equation. -/
def submitSpec : Contract Pair Pair where
  requires p s := p = start ∧ 1 ≤ s
  ensures _ s r :=
    let u := r.2
    u.Valid ∧ u.steps.peak ≤ (if 6 ≤ s then 22 else 25) ∧
    u.cells.peak ≤ s ∧ u.frames.peak ≤ 2 ∧ u.frames.net = 0 ∧
    4 + u.cells.net = (r.1.1.cells : Int) + r.1.2.cells ∧
    ((r.1.1.data = delivered 4 ∧ r.1.2.data = []) ∨
      (s < 6 ∧ r.1.2 = start.2 ∧
        (r.1.1.data = delivered 1 ∨ (s < 3 ∧ r.1.1 = start.1))))

set_option maxHeartbeats 2000000 in
theorem submit_verified : submit.Verified imports submitSpec := by
  rintro _ s ⟨rfl, hs⟩
  simp only [submit, Prog.wp, Prog.transform, Prog.follow, imports, Prog.second, appendSpec, submitSpec]
  refine ⟨?_, ?_⟩
  · exact hs
  rintro ⟨ok | fail, u⟩ h
  · simp only [Sum.elim_inl, id_eq] at h ⊢
    refine ⟨trivial, ?_⟩
    rintro r rfl
    simp [Usage.Valid, Demand.Valid, Usage.invoke, Usage.seq, Demand.seq, Usage.tick, Usage.zero,
      Demand.remaining, Demand.ofGate, Demand.zero, Buffer.cells, start, Buffer.ofList, delivered, trim] at h ⊢
    grind
  · simp only [Sum.elim_inr, id_eq] at h ⊢
    obtain ⟨hv, charge, peak, depth, frame, balance, rfl, small, debit⟩ := h
    have net : u.cells.net = 0 := by omega
    simp only [Usage.tick, Demand.remaining, Demand.ofGate, Demand.zero, Usage.zero, net, Int.sub_zero, Int.toNat_natCast]
    refine ⟨hs, ?_⟩
    rintro ⟨ok | fail, v⟩ k <;>
      simp [Usage.Valid, Demand.Valid, Usage.invoke, Usage.seq, Demand.seq, Usage.tick,
        Demand.remaining, Demand.ofGate, Demand.zero, Buffer.cells, start, Buffer.ofList, delivered, Buffer.required,
        net] at * <;> grind

def setup : Prog Op Unit Pair :=
  .prim .newBuffer ⟶ .prim (.push 41) ⟶ .unit ⟶ .second (.prim .newBuffer ⟶ .prim (.push 9))

def cleanup : Prog Op Pair Unit :=
  .first (.prim .drop) ⟶ .swap ⟶ .ununit ⟶ .prim .drop

def client (f : Provider) : Prog Op Unit Pair := setup ⟶ submit.link (table f)
def pool (f : Provider) : Prog Op Unit Unit := client f ⟶ cleanup

/-- Observe both owners just before dropping them. Include both drops in the receipt. -/
def run (f : Provider) (cells : Nat) : Pair × Usage :=
  let r := (client f).run sem () cells
  (r.1, r.2.seq (cleanup.run sem r.1 (r.2.cells.remaining cells)).2)

theorem pool_run (f : Provider) (cells : Nat) :
    (pool f).run sem () cells = ((), (run f cells).2) := rfl

def allowance (cells : Nat) := if 10 ≤ cells then 30 else 33

/-- With one cell for scratch, setup, retry and cleanup fit for every
provider. With six free cells after setup, refusal is impossible. -/
theorem portable {f : Provider} (cert : Conforms f) (cells : Nat) (space : 5 ≤ cells) :
    let r := run f cells
    r.2.Fits ⟨allowance cells, cells, 2⟩ ∧ r.2.cells.net = 0 ∧ r.2.frames.net = 0 ∧
    ((r.1.1.data = delivered 4 ∧ r.1.2.data = []) ∨
      (cells < 10 ∧ r.1.2 = start.2 ∧
        (r.1.1.data = delivered 1 ∨ (cells < 7 ∧ r.1.1 = start.1)))) := by
  have valid := Prog.link_sound submit_verified (implements cert) start (cells - 4)
    ⟨rfl, by omega⟩
  have enter : setup.run sem () cells =
      (start, ⟨.ofGate 6 0, .ofGate 4 0, .zero⟩) := rfl
  have left : (Demand.ofGate 4 0).remaining cells = cells - 4 := by
    simp [Demand.remaining, Demand.ofGate]; omega
  simp only [run, client, Prog.run, Prog.thenRun, enter, left]
  generalize (submit.link (table f)).run sem start (cells-4) = r at *
  obtain ⟨⟨a,b⟩,u⟩ := r
  simp only [submitSpec] at valid
  obtain ⟨v, grant, peak, depth, frames, restored, result⟩ := valid
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Usage.Valid, Demand.Valid] at v
    simp [Usage.Fits, allowance, cleanup, Prog.run, Prog.thenRun, sem, release, Usage.seq,
      Demand.seq, Demand.zero, Demand.ofGate, Usage.zero]
    have eq : 6 ≤ cells - 4 ↔ 10 ≤ cells := by omega
    simp only [eq] at grant
    by_cases many : 10 ≤ cells <;> simp [many] at grant ⊢ <;> omega
  · simp [cleanup, Prog.run, Prog.thenRun, sem, release, Usage.seq, Demand.seq, Demand.ofGate,
      Demand.zero, Usage.zero]
    omega
  · simp [cleanup, Prog.run, Prog.thenRun, sem, release, Usage.seq, Demand.seq, Demand.zero,
      Usage.zero, frames]
  · rcases result with done | ⟨small, scratch, one | ⟨short, same⟩⟩
    · exact .inl done
    · exact .inr ⟨by omega, scratch, .inl one⟩
    · exact .inr ⟨by omega, scratch, .inr ⟨by omega, same⟩⟩

theorem funded {f : Provider} (cert : Conforms f) (b : Budget)
    (space : 5 ≤ b.cells) (steps : allowance b.cells ≤ b.steps) (frames : 2 ≤ b.frames) :
    (pool f).admit sem () b = some ((), (run f b.cells).2) := by
  have h := (portable cert _ space).1
  apply (Prog.admit_iff Store.valid _ _ _ _).mpr
  exact ⟨pool_run .., Nat.le_trans h.1 steps, h.2.1, Nat.le_trans h.2.2 frames⟩

theorem one_or_four {f : Provider} (cert : Conforms f) (n : Nat) (room : 7 ≤ n) :
    (run f n).1.1.data = delivered 4 ∨ (run f n).1.1.data = delivered 1 := by
  rcases (portable cert n (by omega)).2.2.2 with done | ⟨_, _, one | no⟩
  · exact .inl done.1
  · exact .inr one
  · have := no.1; omega

theorem four {f : Provider} (cert : Conforms f) (n : Nat) (room : 10 ≤ n) :
    (run f n).1.1.data = delivered 4 ∧ (run f n).1.2.data = [] :=
  (portable cert n (by omega)).2.2.2.resolve_right (fun h => Nat.not_lt.mpr room h.1)

/-- An implementable common promise. Lower-capacity links can disagree
about how many copies were appended. -/
def copies (cells : Nat) : List Nat :=
  if 10 ≤ cells then [4] else if 7 ≤ cells then [1, 4] else [0, 1, 4]

theorem guarantee {f : Provider} (cert : Conforms f) (n : Nat) (space : 5 ≤ n) :
    (pool f).admit Store.sem () ⟨allowance n, n, 2⟩ = some ((), (run f n).2) ∧
    ∃ k ∈ copies n, (run f n).1.1.data = delivered k := by
  refine ⟨funded cert _ space (Nat.le_refl _) (Nat.le_refl _), ?_⟩
  rcases (portable cert n space).2.2.2 with done | ⟨small, _, one | ⟨short, same⟩⟩
  · exact ⟨4, by unfold copies; split <;> (try split) <;> decide, done.1⟩
  · exact ⟨1, by unfold copies; rw [ite_eq_right (Nat.not_le.mpr small)]; split <;> decide, one⟩
  · exact ⟨0, by simp [copies, Nat.not_le.mpr small, Nat.not_le.mpr short], by rw [same]; rfl⟩

/-- Boundary witnesses are ordinary kernel computations on linked programs. -/
theorem boundaries :
    (run buffered 6).1.1.data = delivered 0 ∧
    (run buffered 9).1.1.data = delivered 1 ∧ (run direct 9).1.1.data = delivered 4 ∧
    (run buffered 9).2.steps.peak = 33 ∧ (run buffered 10).2.steps.peak = 30 := by
  decide +kernel

end V.SampleLog
