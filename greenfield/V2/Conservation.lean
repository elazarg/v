import V2.Static

/-!
# Conservation of cells, call frames and spendable credit

Every checked block accounts for both its inputs and outputs. Temporary
storage may raise the peak, but the net change in occupied cells equals
the difference of their footprints. A negative step debit is possible only
if the block releases enough credits held by an input owner. In particular
a closed program cannot create credit or retain storage.
-/

namespace V2.Static
open Store

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}

def Balanced (i : Account α) (j : Account β) (a : α) (r : β × Usage) : Prop :=
  (i.cells a : Int) + r.2.cells.net = j.cells r.1 ∧
  r.2.frames.net = 0 ∧
  (i.held a : Int) + r.2.steps.net ≥ j.held r.1

theorem Balanced.seq {a : α} {r : β × Usage} {t : γ × Usage}
    (h : Balanced i j a r) (f : Balanced j k r.1 t) :
    Balanced i k a (t.1, r.2.seq t.2) := by
  simp only [Balanced, Usage.seq, Demand.seq] at *
  omega

theorem Balanced.first {a : α} {r : β × Usage} (h : Balanced i j a r) (k : Account γ) (c : γ) :
    Balanced (pair i k) (pair j k) (a, c) ((r.1, c), r.2) := by
  simp only [Balanced, pair] at *
  omega

theorem Balanced.invoke {a : α} {r : β × Usage} (h : Balanced i j a r) :
    Balanced i j a (r.1, r.2.invoke) := by
  simp only [Balanced, Usage.invoke, Demand.seq, Demand.ofGate] at *
  omega

theorem primitive_balanced (op : Op α β) (a : α) (s : Nat) :
    Balanced (inputSize op) (outputSize op) a (sem op a s) := by
  cases op
  case edit e =>
    have same := e.same a
    simp only [Account.totals, Prod.mk.injEq] at same
    simp [Balanced, inputSize, outputSize, sem, Usage.tick, Demand.zero, Demand.ofGate] <;> omega
  case pushWord =>
    obtain ⟨b,x⟩ := a
    simp only [sem, push]
    split <;> simp [Balanced, inputSize, outputSize, pair, wordSize, bufferSize, Usage.tick,
      Demand.zero, Demand.ofGate, Buffer.cells] <;> omega
  case request =>
    simp only [sem, Buffer.reserve, Buffer.reserveUsage]
    split <;> (try split) <;>
      simp [Balanced, inputSize, outputSize, sum, bufferSize, pair, wordSize, pendingSize,
        Pending.held, Buffer.cells, Usage.tick, Demand.zero, Demand.ofGate] <;> omega
  case write =>
    simp [Balanced, inputSize, outputSize, pair, free, sem, write, pendingSize, bufferSize,
      Buffer.cells, Usage.zero, Demand.zero, Pending.held] <;> omega
  case push =>
    simp only [sem, push]
    split <;> simp [Balanced, inputSize, outputSize, bufferSize, Usage.tick, Demand.zero,
      Buffer.cells, Demand.ofGate] <;> omega
  case reserve w =>
    simp only [sem, Buffer.reserve, Buffer.reserveUsage]
    split <;> (try split) <;>
      simp [Balanced, inputSize, outputSize, sum, bufferSize, pendingSize, Pending.held,
        Buffer.cells, Usage.tick, Demand.zero, Demand.ofGate] <;> omega
  case testLen =>
    simp only [sem]
    split <;> simp [Balanced, inputSize, outputSize, sum, bufferSize, Usage.tick,
      Demand.zero, Demand.ofGate]
  all_goals
    simp [Balanced, inputSize, outputSize, sem, unitSize, bufferSize, pendingSize, savedSize,
      pair, Buffer.empty, Buffer.ofList, Buffer.cells, Pending.finish, Pending.cancel,
      Pending.cancelUsage, Pending.finishUsage, trim, Usage.zero, Usage.tick, Demand.zero,
      release, allocate, Demand.ofGate, Pending.held] <;> omega

/-- No choice of branch, allocation success or initial space can break
conservation. The conclusion includes executions too expensive to admit. -/
theorem Shape.balanced {p : Prog Op α β} (h : Shape i j p) (a : α) (s : Nat) :
    Balanced i j a (p.run sem a s) := by
  induction h generalizing s with
  | skip | tick | swap | unit | ununit | inl | inr =>
    simp [Balanced, Prog.run, Usage.zero, Usage.tick, Demand.ofGate, Demand.zero,
      sum, pair, unitSize, Nat.add_comm] <;> omega
  | assoc =>
    obtain ⟨⟨a,b⟩,c⟩ := a
    simp [Balanced, Prog.run, pair, Usage.zero, Demand.zero, Nat.add_assoc]
  | dist =>
    obtain ⟨x,y⟩ := a
    cases x <;> simp [Balanced, Prog.run, pair, sum, Usage.zero, Demand.zero]
  | prim op => exact primitive_balanced op a s
  | seq _ _ ih ik =>
    simp only [Prog.run, Prog.thenRun]
    exact (ih _ _).seq (ik _ _)
  | first _ ih => exact (ih _ _).first _ _
  | branch _ _ ih ik =>
    cases a with
    | inl x => exact ih x s
    | inr y => exact ik y s
  | @loop _ body n _ _ ih =>
    rw [Prog.run]
    induction n generalizing a s with
    | zero => simp [Prog.iter, Balanced, Usage.zero, Demand.zero]
    | succ n hk =>
      simp only [Prog.iter, Prog.thenRun]
      exact (ih _ _).seq (hk _ _)
  | call _ ih => exact (ih a s).invoke

theorem Block.closed (p : Block unitSize unitSize) (s : Nat) :
    let u := (p.code.run sem () s).2
    u.cells.net = 0 ∧ u.frames.net = 0 ∧ 0 ≤ u.steps.net := by
  simpa [Balanced, unitSize] using p.shape.balanced () s

/-- The same accounting also applies to a real admission. The free steps
decrease by the actual net debit and all storage and frames are restored. -/
theorem Block.settled (p : Block unitSize unitSize) (b : Budget) (r : Unit × Usage)
    (admitted : p.code.admit sem () b = some r) :
    let final := r.2.remaining b
    final.cells = b.cells ∧ final.frames = b.frames ∧
      final.steps ≤ b.steps ∧ (final.steps : Int) + r.2.steps.net = b.steps := by
  obtain ⟨rfl, fits⟩ := (Prog.admit_iff Store.valid _ _ _ _).mp admitted
  obtain ⟨cells, frames, steps⟩ := p.closed b.cells
  have credit := Demand.balance (Prog.run_valid Store.valid p.code () b.cells).1 fits.1
  simp only [Usage.remaining, cells, frames, Demand.remaining, Int.sub_zero, Int.toNat_natCast,
    true_and]
  unfold Demand.remaining at credit
  omega

end V2.Static
