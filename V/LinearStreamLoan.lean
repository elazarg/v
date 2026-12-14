import V.StreamContract
import V.FallibleLoan

namespace V.Linear.Code
open Owned

variable {k : Nat} {A : Type} [Footprint A] [Tagged A]

abbrev streamInput := Port.pair .array .array

/-- A preallocated stream can promise a separate refusal debit. The
    reader stays live, and retains its facts on either exit. -/
private def streamPolicy (fee depth refusal : Nat) (price : Time k) (emits : List Nat) :
    Loan.Policy k :=
  ⟨fee, depth, price, .const refusal, if emits = [0] then .const 0 else .capacity,
    .pair .any .same⟩

private theorem stream_storage {dst : Buffer} {space budget added depth refusal : Nat} {r : Bool}
    (src : Buffer) (rates : List Nat) (out : Borrow.StreamOut dst space budget added depth r)
    (cert : Borrow.Stream.Admitted out refusal) (slots : added ≤ if rates = [0] then 0 else src.data.size) :
    out.after.capacity + out.scratch - dst.capacity ≤
      if rates = [0] then 0 else 1 + dst.capacity + (1 + src.capacity) - 1 := by
  cases full : out.result.isFull with
  | false =>
    obtain ⟨cap, scratch⟩ := cert.success full
    have := dst.fits
    have := src.fits
    rw [cap, scratch]
    by_cases z : rates = [0] <;> simp only [z, ↓reduceIte] at slots ⊢ <;> split <;> omega
  | true =>
    obtain ⟨same, scratch⟩ := out.unchanged full
    simp [same, scratch]

variable (f : Borrow.StreamFn)
  (cert : Borrow.Stream.Admission f.decl f.plan f.limit f.markers f.emits f.depth f.run)
  (checked : f.admission = some cert)
  (markers : f.markers = 0) (emits : f.emits = [1] ∨ f.emits = [0])
  (args : Vector (Operand k) f.decl.params.length) (price : Time k)
  (sound : ∀ n xs, f.bound.eval n ≤ price.eval n xs)

/-- A preallocated stream with one reader emits at most one word per
    source word. Specialize the gate using the actual word arguments. -/
def streamLoan (deliver : OnSuccess streamInput f.decl.returnsWord A) :
    Code k streamInput.El (A ⊕ (streamInput.El ⊕ Empty)) :=
  let fee := 1 + f.decl.params.length
  let policy := streamPolicy fee f.depth cert.refusal price f.emits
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
        (f.markers + Borrow.Stream.bill f.emits [src]) ≤
          if f.emits = [0] then 0 else src.data.size := by
      rcases emits with h | h <;> simp [markers, h, Borrow.Stream.bill, Borrow.Stream.growth]
      all_goals split <;> omega
    have bound : grant ≤ price.eval (1 + dst.capacity + (1 + src.capacity) - 1) xs := by
      refine Nat.le_trans (f.plan.eval_le dst [src] words.toList)
        (Nat.le_trans (f.ceiling _ _) (Nat.le_trans (sound _ xs) (price.mono xs ?_)))
      have := dst.fits
      have := src.fits
      simp [Borrow.Stream.size]
      omega
    return ⟨_, Loan.covers (payload := .pair .array .array) (before := pair)
      policy deliver out.result (out.after, src) grant debit out.work peak paid rfl
      (by
        change 1 + out.after.capacity + (1 + src.capacity) ≤
          1 + dst.capacity + (1 + src.capacity) + peak
        unfold peak initial
        omega)
      (by have := out.fits; unfold peak initial; omega) xs bound
      (by
        have safe := stream_storage src f.emits out valid slots
        change peak ≤ policy.storage.eval (1 + dst.capacity + (1 + src.capacity) - 1) xs
        unfold policy streamPolicy
        by_cases z : f.emits = [0] <;> simpa [z, peak, initial] using safe)
      (fun _ => Path.Rel.pair Path.any_rel Path.same_rel)
      (fun full => by
        obtain ⟨same, scratch⟩ := out.unchanged full
        refine ⟨by rw [same]; rfl, by simp [peak, initial, same, scratch], ?_⟩
        change debit ≤ (Time.const cert.refusal).eval _ xs
        rw [Time.eval_const]
        unfold debit
        rw [full]
        exact f.debit_full checked (valid.work full))⟩⟩

def borrowStream : Body k streamInput loanResult :=
  streamLoan f cert checked markers emits args price sound .discard

variable (xs : Vector Word k) (b src : Buffer) (s : Nat) (gate : Nat → Except String Unit)

theorem borrowStream_denied {msg : String}
    (denied : gate (1 + f.decl.params.length +
      f.plan.eval b [src] (args.map (Operand.read xs)).toList) = .error msg) :
    (borrowStream f cert checked markers emits args price sound).run xs (b, src) s gate = .error msg := by
  simp only [borrowStream, streamLoan, denied]; rfl

/-- Both loan forms deliver the same execution's exit and owners. Public
    debit governs sequencing, while actual work determines settlement. -/
theorem streamLoan_receipt (deliver : OnSuccess streamInput f.decl.returnsWord A)
    (allowed : gate (1 + f.decl.params.length +
      f.plan.eval b [src] (args.map (Operand.read xs)).toList) = .ok ()) :
    let words := args.map (Operand.read xs)
    let grant := f.plan.eval b [src] words.toList
    let fee := 1 + f.decl.params.length
    let out := f.run b [src] words s
    let debit := f.debit grant out.work out.result.isFull
    ∃ receipt, (streamLoan f cert checked markers emits args price sound deliver).run xs (b, src) s gate =
        .ok receipt ∧
      let u := receipt.val
      u.need = fee + grant ∧ u.give = grant - debit ∧ u.work = fee + debit ∧
      u.spent = fee + out.work ∧ u.returned = grant - out.work ∧
      u.frames = 1 + f.depth ∧
      u.out = deliver.exit (out.after, src) out.result ∧
      u.peak = out.after.capacity + out.scratch - b.capacity := by
  intro words grant fee out debit
  have paid : out.work ≤ debit ∧ debit ≤ grant := f.debit_sound b [src] words s
  simp only [streamLoan, allowed]
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change fee + debit - (debit - out.work) = _
    omega
  · change grant - debit + (debit - out.work) = _
    omega

theorem streamLoan_responsive (deliver : OnSuccess streamInput f.decl.returnsWord A) :
    (streamLoan f cert checked markers emits args price sound deliver).Responsive := by
  intro xs pair s
  obtain ⟨u, run, need, _⟩ := streamLoan_receipt f cert checked markers emits args price sound
    xs pair.1 pair.2 s (fun _ => .ok ()) deliver rfl
  refine ⟨u, fun gate allow => Eq.trans ?_ run⟩
  have pass := allow _ (Nat.le_of_eq need.symm)
  simp only [streamLoan]
  erw [pass]
  rfl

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
  obtain ⟨u, run, need, give, work, spent, returned, frames, exit, peak⟩ :=
    streamLoan_receipt f cert checked markers emits args price sound xs b src s gate .discard allowed
  refine ⟨u, run, need, give, work, spent, returned, frames, ?_⟩
  cases h : out.result with
  | ok v =>
    refine .inl ⟨rfl, ?_, peak⟩
    rw [exit, h]
    rfl
  | full =>
    have full : out.result.isFull = true := by rw [h]; rfl
    obtain ⟨same, scratch⟩ := out.unchanged full
    have refused : debit ≤ cert.refusal := by
      unfold debit
      rw [full]
      exact f.debit_full checked ((cert.sound b [src] words s).work full)
    refine .inr ⟨rfl, ?_, ?_, ?_⟩
    · rw [exit, h, same]; rfl
    · rw [peak, same, scratch]; simp
    · rw [work]
      exact Nat.add_le_add_left refused fee

end V.Linear.Code
