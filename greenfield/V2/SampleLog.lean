import V2.Contract
import V2.Store

/-!
# One contract for two allocation strategies

The concrete linked programs hold either zero or one private cell across
the reservation. The caller uses only the contract. All prices here include
dispatch. The single spare cell in the success threshold is public slack.
-/
namespace V2.SampleLog
open Store

abbrev Result := Sum Buffer Buffer
abbrev Provider := Nat → Word → Prog Op Buffer Result

local infixr:55 " ⟶ " => Prog.seq

def direct : Provider := fun k x =>
  .call (.prim (.reserve k) ⟶ .tick 2 ⟶ .branch (.prim (.fill x) ⟶ .inl) .inr)

def buffered : Provider := fun k x =>
  .call (.unit ⟶ .second (.prim (.save x)) ⟶ .tick 2 ⟶
    .first (.prim (.reserve k)) ⟶ .dist ⟶ .tick 2 ⟶
    .branch (.prim .fillSaved ⟶ .inl) (.second (.prim .release) ⟶ .ununit ⟶ .inr))

/-- The refusal condition is a necessary condition. A provider with lower
storage needs may succeed earlier. The refunded part of the gate matters
when the continuation must retry. -/
def appendSpec (k : Nat) (x : Word) : Contract Buffer Result where
  requires _ s := 1 ≤ s
  ensures b s r :=
    let u := r.2
    u.Valid ∧ u.steps.peak ≤ b.data.length + k + 9 ∧
    u.cells.peak ≤ s ∧ u.frames.peak ≤ 1 ∧ u.frames.net = 0 ∧
    u.cells.net + b.cells = ((r.1.elim id id).cells : Int) ∧
    match r.1 with
    | .inl out => out.data = b.data ++ List.replicate k x
    | .inr out => out = b ∧ s < 1 + b.required k ∧ u.steps.net ≤ 9

def Conforms (f : Provider) : Prop :=
  ∀ k x, (appendSpec k x).Models ((f k x).run sem)

set_option maxHeartbeats 1200000 in
theorem direct_ok : Conforms direct := by
  intro k x b s room
  have fits := b.fits
  simp only [appendSpec] at room
  simp only [appendSpec, direct, Prog.run, Prog.thenRun, sem, Buffer.reserve, Buffer.reserveUsage,
    Buffer.required]
  split
  rotate_left; split
  all_goals
    simp [Usage.Valid, Demand.Valid, Usage.invoke, Usage.seq, Usage.tick, Usage.zero, Buffer.cells,
      Demand.seq, Demand.ofGate, Demand.zero, Pending.finishUsage, Pending.finish] <;> omega

set_option maxHeartbeats 2000000 in
theorem buffered_ok : Conforms buffered := by
  intro k x b s room
  have fits := b.fits
  simp only [appendSpec] at room
  simp only [appendSpec, buffered, Prog.run, Prog.thenRun, Prog.second, sem,
    allocate, release, Usage.tick, Demand.remaining, Demand.ofGate, Demand.zero,
    Usage.zero, Usage.seq, Demand.seq]
  simp only [Buffer.reserve, Buffer.reserveUsage, Buffer.required]
  split
  rotate_left; split
  all_goals
    simp [Usage.Valid, Demand.Valid, Usage.invoke, Usage.tick, Buffer.cells,
      Demand.seq, Demand.ofGate, Demand.zero, Pending.finish] <;> omega

/-- Both mutants have an executable witness at a single valid call. -/
def alwaysFull : Provider := fun _ _ => .call (.tick 1 ⟶ .inr)
def writesZero : Provider := fun k _ => buffered k 0

theorem rejects_no_service : ¬ Conforms alwaysFull := by
  intro h
  have bad := h 1 52 .empty 2 (by change 1 ≤ 2; decide)
  exact (by decide : ¬ 2 < 1 + Buffer.empty.required 1) bad.2.2.2.2.2.2.2.1

theorem rejects_wrong_word : ¬ Conforms writesZero := by
  intro h
  have bad := h 1 52 .empty 2 (by change 1 ≤ 2; decide)
  have words := bad.2.2.2.2.2.2
  change [(0 : Word)] = [52] at words
  contradiction

end V2.SampleLog
