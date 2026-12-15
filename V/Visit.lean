import V.Batch

namespace V.Borrow

/-- A reusable void helper whose ability to grow depends on one argument.
    At or above the limit the helper can still edit existing words. -/
structure Visit (k : Nat) where
  index : Fin k
  below : Program k false
  full : Tail k false false

variable {k : Nat}

/-- A direct call pays for the length test and the selected arm. Only the
    arm below the limit can request a new allocation or refuse the call. -/
def Visit.program (v : Visit k) : Program k false where
  bound := .add (.lit 1) (v.below.bound.common v.full.bound).bound
  spareBound := .add (.lit 1) (v.below.spareBound.common v.full.bound).bound
  depth := max v.below.depth v.full.depth
  run b args space :=
    if b.data.size < (args.get v.index).val then
      let sub := v.below.run b args space
      ⟨sub.result, sub.after, 1 + sub.work, sub.scratch,
        Nat.add_le_add_left (Nat.le_trans sub.paid ((v.below.bound.common v.full.bound).left _)) _,
        sub.fits, sub.storage, sub.length, sub.unchanged, ⟨sub.peak.val, by have := sub.peak.isLt; omega⟩⟩
    else
      let sub := v.full.run b args (by simp)
      ⟨.ok sub.result, sub.after, 1 + sub.work, 0,
        Nat.add_le_add_left (Nat.le_trans sub.paid ((v.below.bound.common v.full.bound).right _)) _,
        by rw [sub.capacity]; omega, by rw [sub.capacity]; omega,
        by have := sub.length; simp only [Bool.toNat_false] at this; omega,
        by simp [Completion.isFull], ⟨sub.peak.val, by have := sub.peak.isLt; omega⟩⟩
  sparePaid b args space room := by
    dsimp only
    split
    · exact Nat.add_le_add_left (Nat.le_trans (v.below.sparePaid b args space room)
        ((v.below.spareBound.common v.full.bound).left _)) 1
    · exact Nat.add_le_add_left (Nat.le_trans (v.full.run b args (by simp)).paid
        ((v.below.spareBound.common v.full.bound).right _)) 1
  spare b args space room := by
    dsimp only
    split
    · exact v.below.spare b args space room
    · exact ⟨rfl, (v.full.run b args (by simp)).capacity, rfl⟩

private theorem prepared_run (p : Program k false) (b : Buffer) (args : Vector Word k)
    (room : b.data.size < b.capacity) :
    let direct := p.run b args 0
    let sub := p.prepared.run b args (fun _ => room)
    direct.result = .ok .done ∧ direct.scratch = 0 ∧ sub.after = direct.after ∧
      sub.work = direct.work ∧ sub.peak.val = direct.peak.val := by
  have good := p.spare b args 0 room
  dsimp only [Program.prepared]
  split
  · rename_i result h
    cases result
    exact ⟨h, good.2.2, rfl, rfl, rfl⟩
  · rename_i h
    have ok : (p.run b args 0).result.isFull = false := good.1
    simp [h, Completion.isFull] at ok

/-- For any argument map preserving the selected limit, a prepared step
    performs exactly the direct call, plus loop, dispatch and argument work.
    The full arm needs no spare slot, even on a full destination. -/
theorem Visit.capped_run (v : Visit k) (b : Buffer) (limit dispatch cost : Nat)
    (pass : Word → Timed (Vector Word k) cost) (x : Word)
    (stable : ((pass x).val.get v.index).val = limit)
    (space : b.data.size + Batch.allowance true (some limit) b.data.size 1 ≤ b.capacity) :
    let direct := v.program.run b (pass x).val 0
    let kernel := Batch.Kernel.capped limit v.below.prepared v.full dispatch cost pass
    let step := kernel.run b x space
    direct.result = .ok .done ∧ direct.scratch = 0 ∧ step.after = direct.after ∧
      step.work = 1 + dispatch + (pass x).spent + direct.work ∧
      step.peak.val = dispatch + direct.peak.val := by
  dsimp only [Visit.program, Batch.Kernel.capped]
  rw [stable]
  by_cases grow : b.data.size < limit
  · have room : b.data.size < b.capacity := by simp [Batch.allowance] at space; omega
    obtain ⟨ok, scratch, after, work, peak⟩ := prepared_run v.below b (pass x).val room
    rw [ite_eq_left grow, dite_eq_left grow]
    dsimp only
    exact ⟨ok, scratch, after, by rw [work]; omega, by rw [peak]⟩
  · rw [ite_eq_right grow, dite_eq_right grow]
    dsimp only
    exact ⟨by cases (v.full.run b (pass x).val (by simp)).result; rfl, rfl, rfl, by omega, rfl⟩

private def Visit.checkPrice (v : Visit k) : (budget : Option Cost) →
    Except String (PLift (budget.getD v.program.spareBound = v.program.spareBound ∨
      ∀ m, v.program.bound.eval m ≤ (budget.getD v.program.spareBound).eval m))
  | none => .ok ⟨.inl rfl⟩
  | some price => do
    let some proof := v.program.bound.proveBound price
      | throw (v.program.bound.boundFailure price)
    return ⟨.inr proof.sound⟩

/-- A stable caller parameter supplies the limit slot on every visit.
    The same kernel can use its prepared estimate or a padded public price. -/
def Visit.policy (v : Visit k) (index : Fin n) (dispatch cost : Nat)
    (prepare : Vector Word m → Word → Timed (Vector Word k) cost) (budget : Option Cost) :
    Except String (Batch.Policy n m) := do
  let price := budget.getD v.program.spareBound
  let ⟨valid⟩ ← v.checkPrice budget
  return {
    index
    price := .add (.lit (1 + dispatch + cost)) price
    depth := dispatch + v.program.depth
    run args frame b x space := by
      let pass := fun y => (prepare frame y).map fun words =>
        words.set v.index.val (args.get index) v.index.isLt
      let limit := (args.get index).val
      let step := (Batch.Kernel.capped limit v.below.prepared v.full dispatch cost pass).run b x space
      refine ⟨.done, step.after, step.work, step.peak, step.capacity, step.length, ?_⟩
      change step.work ≤ 1 + dispatch + cost + price.eval b.data.size
      change price = v.program.spareBound ∨ (∀ m, v.program.bound.eval m ≤ price.eval m) at valid
      rcases valid with inferred | published
      · have paid := step.paid
        change step.work ≤ 1 + (1 + dispatch + cost) +
          (v.below.spareBound.common v.full.bound).bound.eval b.data.size at paid
        rw [inferred]
        change step.work ≤ 1 + dispatch + cost + (1 +
          (v.below.spareBound.common v.full.bound).bound.eval b.data.size)
        omega
      · have stable : ((pass x).val.get v.index).val = limit := by
          change ((pass x).val[v.index.val]).val = (args.get index).val
          simp [pass, Timed.map]
        have same := v.capped_run b limit dispatch cost pass x stable space
        rw [show step.work = _ from same.2.2.2.1]
        exact Nat.add_le_add (Nat.add_le_add_left (pass x).paid _)
          (Nat.le_trans (v.program.run b (pass x).val 0).paid (published _))
  }

end V.Borrow
