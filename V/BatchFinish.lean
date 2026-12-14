import V.Preallocate

namespace V.Borrow

private theorem finalLength_eq (d : Nat) (inputs : List Buffer) (rate : Nat)
    (index : Option (Fin n)) (args : Vector Word n) :
    Stream.finalLength d (inputs.headD Buffer.empty).data.size rate (index.map Fin.val)
      args.toList = d + Stream.growth index args d (Stream.bill [rate] inputs) := by
  have amount : Stream.bill [rate] inputs = rate * (inputs.headD Buffer.empty).data.size := by
    cases inputs <;> simp [Stream.bill, Buffer.empty]
  rw [amount]
  cases index with
  | none => rfl
  | some i =>
    have key : args.toList[i.val]? = some (args.get i) := by
      rw [List.getElem?_eq_getElem (by simp)]
      simp; rfl
    simp only [Stream.finalLength, Option.map_some, Option.bind_some, key, Stream.growth]

/-- One fixed-length call runs on the actual destination after a successful
    batch, even for an empty input. Its result is the result of the stream.
    Refusal skips the call and carries no result at either return type. -/
def StreamFn.finishBatch {r : Bool} (f : StreamFn) (p : Tail 0 false r) (dispatch : Nat)
    (budget : Option Cost) : Except String StreamFn := do
  let rate := f.emits.headD 0
  if valid : f.markers = 0 ∧ f.emits = [rate] ∧ rate ≤ 1 then
    -- As in Routine.forwardFrame, an explicit word return costs one step.
    let call := p.forward r.toNat id dispatch
    let shape := Stream.Plan.finish f.plan rate (f.limit.map Fin.val) call.bound
    let estimate := Cost.add f.bound call.bound
    have upper (b : Buffer) (inputs : List Buffer) :
        shape.eval b inputs ≤ estimate.eval (b.data.size + Stream.size inputs) := by
      simp only [shape, Stream.Plan.eval, Stream.finalLength_nil, estimate, Cost.eval]
      apply Nat.add_le_add (f.ceiling b inputs) (Cost.eval_mono _ _)
      have small : (inputs.headD Buffer.empty).data.size ≤ Stream.size inputs := by
        cases inputs <;> simp [Stream.size, Buffer.empty]
      have h := Nat.mul_le_mul_right (inputs.headD Buffer.empty).data.size valid.2.2
      omega
    Stream.publish { f.decl with budget, returnsWord := r } estimate shape upper [rate]
      (max f.depth call.depth) f.limit (f.admission.map Stream.Admission.refusal)
      fun b inputs args space grant covered => by
        let out := f.run b inputs args space
        have admitted (n : Nat) (hn : n ∈ f.admission.map Stream.Admission.refusal) :
            Stream.Admitted out n := by
          obtain ⟨cert, _, rfl⟩ := Option.map_eq_some_iff.mp hn
          exact cert.sound b inputs args space
        simp only [shape, Stream.Plan.eval, finalLength_eq] at covered
        rw [show Stream.bill [rate] inputs = f.markers + Stream.bill f.emits inputs by
          rw [valid.1, valid.2.1, Nat.zero_add]] at covered ⊢
        have len := out.length
        by_cases full : out.result.isFull = true
        · refine ⟨⟨.full, out.after, out.work, out.scratch,
            Nat.le_trans out.paid (Nat.le_trans (Nat.le_add_right ..) covered),
            out.fits, len, ⟨out.peak.val, by have := out.peak.isLt; omega⟩, fun _ => out.unchanged full⟩, ?_⟩
          intro n hn
          have h := admitted n hn
          exact ⟨iff_of_true rfl (h.full.mp full), fun _ => h.work full, by simp [Completion.isFull]⟩
        · let sub := call.run out.after #v[] (by simp)
          have paid := Nat.le_trans sub.paid (Cost.eval_mono call.bound len.2)
          refine ⟨⟨.ok sub.result, sub.after, out.work + sub.work, out.scratch,
            Nat.le_trans (Nat.add_le_add out.paid paid) covered,
            by rw [sub.capacity]; exact out.fits,
            by have h := sub.length; simp only [Bool.toNat_false] at h; omega,
            ⟨max out.peak.val sub.peak.val, by
              have := out.peak.isLt
              have := sub.peak.isLt
              omega⟩, by simp [Completion.isFull]⟩, ?_⟩
          intro n hn
          have h := admitted n hn
          have ok := h.success (Bool.eq_false_iff.mpr full)
          exact ⟨iff_of_false (by simp [Completion.isFull]) (mt h.full.mpr full), by simp [Completion.isFull],
            fun _ => ⟨sub.capacity.trans ok.1, ok.2⟩⟩
  else
    throw "a final helper requires a batch with at most one append per input word"

end V.Borrow
