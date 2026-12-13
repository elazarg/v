import V.StreamContract
import V.Linear

namespace V.Linear.Code
open Owned

variable {k : Nat}

private def streamPair (dst src : Buffer) : Port.El (.pair .array .array) := (dst, src)

private def streamExit (full : Bool) (after src : Buffer) : loanResult.El :=
  if full then Sum.inr (Sum.inl (after, src)) else Sum.inl (after, src)

private theorem streamExit_cells (full : Bool) (after src : Buffer) :
    cells (streamExit full after src) = 1 + after.capacity + (1 + src.capacity) := by
  cases full <;> rfl

variable {dst : Buffer} {space budget added depth : Nat} {r : Bool}

/-- The source stays live during any copy. Only the old destination
    allocation can offset the peak reported by the stream. -/
@[inline] private def streamReceipt (src : Buffer) (fee initial : Nat) (hc : initial = dst.capacity)
    (out : Borrow.StreamOut dst space budget added depth r)
    (debit : Nat) (paid : out.work ≤ debit ∧ debit ≤ budget) :
    Receipt (streamPair dst src) loanResult.El space :=
  ⟨streamExit out.result.isFull out.after src, fee + budget, budget - debit,
    fee + debit, out.after.capacity + out.scratch - initial, 1 + depth,
    by
      have clear : held (streamExit out.result.isFull out.after src) = 0 := by
        cases out.result.isFull <;> rfl
      rw [clear]
      change 0 + _ = _
      omega,
    by
      rw [streamExit_cells, hc]
      change _ ≤ (1 + dst.capacity + (1 + src.capacity)) + _
      omega,
    by have := out.fits; omega,
    debit - out.work, by omega⟩

/-- Both exits require the grant up front. Only the success path may
    grow the destination. The reader keeps its mark on either exit.
    Refusal also keeps the destination mark and leaves a constant debit. -/
private def streamFlow (fee depth refusal : Nat) (price : Time k) : Flow k :=
  let cost := (Time.const fee).add price
  let ok : Effect k := {
    grant := .single cost, debit := cost, depth := 1 + depth,
    peak := .single .capacity, growth := .capacity }
  let full : Effect k := {
    grant := .single cost, debit := .const (fee + refusal),
    depth := 1 + depth, facts.stable := true }
  Flow.binaryWith ok full true (.pair .any .same) .same

private theorem stream_covers (src : Buffer) (fee : Nat) (price : Time k) (xs : Vector Word k)
    {refusal : Nat} (out : Borrow.StreamOut dst space budget added depth r)
    (debit : Nat) (paid : out.work ≤ debit ∧ debit ≤ budget)
    (refused : out.result.isFull = true → debit ≤ refusal)
    (cert : Borrow.Stream.Admitted out refusal) (slots : added ≤ src.data.size)
    (bound : budget ≤ price.eval (1 + dst.capacity + (1 + src.capacity) - 1) xs) :
    (streamFlow fee depth refusal price).Covers xs (streamReceipt src fee dst.capacity rfl out debit paid) := by
  have total : cells (streamPair dst src) =
      1 + dst.capacity + (1 + src.capacity) := rfl
  cases full : out.result.isFull with
  | false =>
    obtain ⟨cap, scratch⟩ := cert.success full
    have := dst.fits
    have := src.fits
    refine ⟨_, _, List.mem_cons_self, ?_, ?_, by simp [Facts.Holds]⟩
    · simp only [streamReceipt, full]
      exact Path.Rel.wrap (Path.Rel.pair Path.any_rel Path.same_rel) [false]
    · simp [Effect.Covers, streamReceipt, streamExit_cells, total, cap, scratch]
      split <;> omega
  | true =>
    obtain ⟨same, scratch⟩ := out.unchanged full
    have := refused full
    refine ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, ?_⟩
    · simp only [streamReceipt, full, same]
      exact Path.same_rel.wrap [true, false]
    · simp [Effect.Covers, streamReceipt, streamExit_cells, total, same, scratch] <;> omega
    · simp [Facts.Holds, streamReceipt, full]
      rfl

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
  ⟨streamFlow fee f.depth cert.refusal price, fun xs pair space gate => do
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
    return ⟨streamReceipt src fee initial rfl out debit paid,
      stream_covers src fee price xs out debit paid
      (fun full => by
        unfold debit
        rw [full]
        exact f.debit_full checked (valid.work full)) valid
      (by
        simp only [markers, emits, Borrow.Stream.bill, Nat.add_zero, Nat.zero_add, Nat.one_mul]
        unfold Borrow.Stream.growth
        split <;> omega)
      (by
        refine Nat.le_trans (f.plan.eval_le dst [src] words.toList)
          (Nat.le_trans (f.ceiling _ _) (Nat.le_trans (sound _ xs) (price.mono xs ?_)))
        have := dst.fits
        have := src.fits
        simp [Borrow.Stream.size]
        omega)⟩⟩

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
    change streamExit out.result.isFull out.after src = _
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
    · change streamExit out.result.isFull out.after src = _
      rw [full, same]
      rfl
    · change out.after.capacity + out.scratch - b.capacity = 0
      simp [same, scratch]

end V.Linear.Code
