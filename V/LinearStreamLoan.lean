import V.StreamContract
import V.FallibleLoan

namespace V.Linear.Code
open Owned

variable {k : Nat}

/-- A preallocated stream can promise a separate refusal debit. The
    reader stays live, and retains its facts on either exit. -/
private def streamPolicy (fee depth refusal : Nat) (price : Time k) : Loan.Policy k :=
  ⟨fee, depth, price, .const refusal, .capacity, .pair .any .same⟩

private theorem stream_storage {dst : Buffer} {space budget added depth refusal : Nat} {r : Bool}
    (src : Buffer) (out : Borrow.StreamOut dst space budget added depth r)
    (cert : Borrow.Stream.Admitted out refusal) (slots : added ≤ src.data.size) :
    out.after.capacity + out.scratch - dst.capacity ≤ 1 + dst.capacity + (1 + src.capacity) - 1 := by
  cases full : out.result.isFull with
  | false =>
    obtain ⟨cap, scratch⟩ := cert.success full
    have := dst.fits
    have := src.fits
    rw [cap, scratch]
    split <;> omega
  | true =>
    obtain ⟨same, scratch⟩ := out.unchanged full
    simp [same, scratch]

variable (f : Borrow.StreamFn)
  (cert : Borrow.Stream.Admission f.decl f.plan f.limit f.markers f.emits f.depth f.run)
  (checked : f.admission = some cert)
  (markers : f.markers = 0) (emits : f.emits = [1])
  (args : Vector (Operand k) f.decl.params.length) (price : Time k)
  (sound : ∀ n xs, f.bound.eval n ≤ price.eval n xs)

/-- A preallocated stream with one reader emits at most one word per
    source word. Specialize the gate using the actual word arguments. -/
def borrowStream : Body k (.pair .array .array) loanResult :=
  let fee := 1 + f.decl.params.length
  let policy := streamPolicy fee f.depth cert.refusal price
  ⟨policy.flow, fun xs pair space gate => do
    let dst : Buffer := pair.1
    let src : Buffer := pair.2
    let words := args.map (Operand.read xs)
    let grant := f.plan.eval dst [src] words.toList
    gate (fee + grant)
    let initial := dst.capacity
    let out := f.run dst [src] words space
    let debit := f.debit grant out.work out.result.isFull
    have paid := f.debit_sound dst [src] words space
    have valid := cert.sound dst [src] words space
    let peak := out.after.capacity + out.scratch - initial
    have slots : Borrow.Stream.growth f.limit words dst.data.size
        (f.markers + Borrow.Stream.bill f.emits [src]) ≤ src.data.size := by
      simp only [markers, emits, Borrow.Stream.bill, Nat.add_zero, Nat.zero_add, Nat.one_mul]
      unfold Borrow.Stream.growth
      split <;> omega
    have bound : grant ≤ price.eval (1 + dst.capacity + (1 + src.capacity) - 1) xs := by
      refine Nat.le_trans (f.plan.eval_le dst [src] words.toList)
        (Nat.le_trans (f.ceiling _ _) (Nat.le_trans (sound _ xs) (price.mono xs ?_)))
      have := dst.fits
      have := src.fits
      simp [Borrow.Stream.size]
      omega
    return ⟨_, Loan.covers (payload := .pair .array .array) (before := pair)
      policy loanResult.name out.result.isFull (out.after, src) grant debit out.work peak paid rfl
      (by
        change 1 + out.after.capacity + (1 + src.capacity) ≤
          1 + dst.capacity + (1 + src.capacity) + peak
        unfold peak initial
        omega)
      (by have := out.fits; unfold peak initial; omega) xs bound
      (by
        change peak ≤ Form.capacity.eval (1 + dst.capacity + (1 + src.capacity) - 1) xs
        rw [Form.eval_capacity]
        exact stream_storage src out valid slots)
      (fun _ => Path.Rel.pair Path.any_rel Path.same_rel)
      (fun full => by
        obtain ⟨same, scratch⟩ := out.unchanged full
        refine ⟨by rw [same]; rfl, by simp [peak, initial, same, scratch], ?_⟩
        change debit ≤ (Time.const cert.refusal).eval _ xs
        rw [Time.eval_const]
        unfold debit
        rw [full]
        exact f.debit_full checked (valid.work full))⟩⟩

variable (xs : Vector Word k) (b src : Buffer) (s : Nat) (gate : Nat → Except String Unit)

theorem borrowStream_denied {msg : String}
    (denied : gate (1 + f.decl.params.length +
      f.plan.eval b [src] (args.map (Operand.read xs)).toList) = .error msg) :
    (borrowStream f cert checked markers emits args price sound).run xs (b, src) s gate = .error msg := by
  simp only [borrowStream, denied]; rfl

/-- Every admitted call returns the reader and refunds unused work. A
    refusal also returns the original destination with no extra cells. -/
theorem borrowStream_receipt
    (allowed : gate (1 + f.decl.params.length +
      f.plan.eval b [src] (args.map (Operand.read xs)).toList) = .ok ()) :
    let words := args.map (Operand.read xs)
    let grant := f.plan.eval b [src] words.toList
    let fee := 1 + f.decl.params.length
    let out := f.run b [src] words s
    let debit := f.debit grant out.work out.result.isFull
    ∃ receipt, (borrowStream f cert checked markers emits args price sound).run xs (b, src) s gate =
        .ok receipt ∧
      let u := receipt.val
      u.need = fee + grant ∧ u.give = grant - debit ∧ u.work = fee + debit ∧
      u.spent = fee + out.work ∧ u.returned = grant - out.work ∧
      u.frames = 1 + f.depth ∧
      ((out.result.isFull = false ∧ u.out = Sum.inl (out.after, src) ∧
        u.peak = out.after.capacity + out.scratch - b.capacity) ∨
       (out.result.isFull = true ∧ u.out = Sum.inr (Sum.inl (b, src)) ∧
        u.peak = 0 ∧ u.work ≤ fee + cert.refusal)) := by
  intro words grant fee out debit
  have paid : out.work ≤ debit ∧ debit ≤ grant := f.debit_sound b [src] words s
  simp only [borrowStream, allowed]
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · change fee + debit - (debit - out.work) = _
    omega
  · change grant - debit + (debit - out.work) = _
    omega
  by_cases full : out.result.isFull = false
  · left
    refine ⟨full, ?_, rfl⟩
    change Loan.result (payload := .pair .array .array) loanResult.name out.result.isFull (out.after, src) = _
    rw [full]
    rfl
  · right
    have full : out.result.isFull = true := by simpa using full
    obtain ⟨same, scratch⟩ := out.unchanged full
    have refused : debit ≤ cert.refusal := by
      unfold debit
      rw [full]
      exact f.debit_full checked ((cert.sound b [src] words s).work full)
    refine ⟨full, ?_, ?_, Nat.add_le_add_left refused fee⟩
    · change Loan.result (payload := .pair .array .array) loanResult.name out.result.isFull (out.after, src) = _
      rw [full, same]
      rfl
    · change out.after.capacity + out.scratch - b.capacity = 0
      simp [same, scratch]

end V.Linear.Code
