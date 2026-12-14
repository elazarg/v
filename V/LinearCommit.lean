import V.Stream
import V.Linear

namespace V.Linear.Code
open Owned

variable {k : Nat}

private def report (b x y : Buffer) : reportInput.El := (b, x, y)

private def committed (short : Bool) (b x y : Buffer) : commitResult.El :=
  if short then Sum.inr (Sum.inl (report b x y)) else Sum.inl (report b x y)

private theorem committed_cells (short : Bool) (b x y : Buffer) :
    cells (committed short b x y) = 1 + b.capacity + ((1 + x.capacity) + (1 + y.capacity)) := by
  cases short <;> rfl

/-- An inferred entry check can reserve just the refusal charge. An explicit
    budget hides that test, so the caller must still supply the whole grant. -/
private def shortPrice (plan : Borrow.Stream.Plan) (width : Nat) (fallback : Time k) : Time k :=
  match plan with
  | .requireLength n cost _ => if n == width then .const cost else fallback
  | _ => fallback

private theorem shortPrice_le (plan : Borrow.Stream.Plan) (b : Buffer) (inputs : List Buffer)
    (words : List Word) (price : Time k) (c : Nat) (xs : Vector Word k)
    (bound : plan.eval b inputs words ≤ price.eval c xs) (small : b.data.size < width) :
    plan.eval b inputs words ≤ (shortPrice plan width price).eval c xs := by
  cases plan <;> try exact bound
  simp only [shortPrice]
  split
  · next eq =>
      simp only [beq_iff_eq] at eq
      simp [Borrow.Stream.Plan.eval, eq, small]
  · exact bound

private def commitFlow (fee depth : Nat) (price short : Time k) : Flow k :=
  let withFee := fun p => (Time.const fee).add p
  let ok : Effect k := {
    grant := .single (withFee price), debit := withFee price,
    depth := 1 + depth, facts.stable := true }
  let short : Effect k := {
    grant := .single (withFee short), debit := .const (fee + 2),
    depth := 1 + depth, facts.stable := true }
  Flow.binaryWith ok short true .same .same

variable {dst : Buffer} {space grant added depth width : Nat} {r : Bool}

private def commitReceipt (x y : Buffer) (fee : Nat)
    (out : Borrow.StreamOut dst space grant added depth r)
    (valid : Borrow.Stream.CommitEffect out width) :
    Receipt (report dst x y) commitResult.El space :=
  ⟨committed out.result.isFull out.after x y, fee + grant, grant - out.work,
    fee + out.work, 0, 1 + depth,
    by
      have clear : held (committed out.result.isFull out.after x y) = 0 := by
        cases out.result.isFull <;> rfl
      rw [clear]
      change 0 + _ = _
      have := out.paid
      omega,
    by rw [committed_cells, valid.capacity, Nat.add_zero]; exact Nat.le_refl _,
    Nat.zero_le _, 0, Nat.zero_le _⟩

private theorem commit_covers (x y : Buffer) (fee : Nat) (price short : Time k)
    (xs : Vector Word k) (out : Borrow.StreamOut dst space grant added depth r)
    (valid : Borrow.Stream.CommitEffect out width)
    (bound : grant ≤ price.eval (cells (report dst x y) - 1) xs)
    (refusal : dst.data.size < width → grant ≤ short.eval (cells (report dst x y) - 1) xs) :
    (commitFlow fee depth price short).Covers xs (commitReceipt x y fee out valid) := by
  have total : cells (report dst x y) =
      1 + dst.capacity + ((1 + x.capacity) + (1 + y.capacity)) := rfl
  have kept : Path.same.Rel xs (tags (report dst x y)) (tags (report out.after x y)) := by
    change Path.same.Rel xs (.pair (tags dst) (.pair (tags x) (tags y)))
      (.pair (tags out.after) (.pair (tags x) (tags y)))
    simp only [tags, valid.capacity, valid.length]
    exact Path.same_rel
  cases h : out.result.isFull with
  | false =>
    refine ⟨_, _, List.mem_cons_self, ?_, ?_, ?_⟩
    · simp only [commitReceipt, h]; exact kept.wrap [false]
    · simp [Effect.Covers, commitReceipt, committed_cells, valid.capacity, ← total] <;> omega
    · simp [Facts.Holds, commitReceipt, h]; rfl
  | true =>
    have priceShort := refusal (valid.short.mp h)
    have := valid.work h
    refine ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, ?_⟩
    · simp only [commitReceipt, h]; exact kept.wrap [true, false]
    · simp [Effect.Covers, commitReceipt, committed_cells, valid.capacity, ← total] <;> omega
    · simp [Facts.Holds, commitReceipt, h]; rfl

variable (f : Borrow.StreamFn)
    (cert : Borrow.Stream.Commit f.decl f.plan f.limit f.markers f.emits f.depth f.run)
    (args : Vector (Operand k) f.decl.params.length) (price : Time k)
    (sound : ∀ n xs, f.bound.eval n ≤ price.eval n xs)

/-- Both readers and the entire old report stay live. The report is
    updated in place only after a successful scan. -/
def borrowCommit : Body k reportInput commitResult :=
  let fee := 1 + f.decl.params.length
  let short := shortPrice f.plan cert.width price
  ⟨commitFlow fee f.depth price short, fun xs buffers space gate => do
    let b : Buffer := buffers.1
    let x : Buffer := buffers.2.1
    let y : Buffer := buffers.2.2
    let words := args.map (Operand.read xs)
    let grant := f.plan.eval b [x,y] words.toList
    gate (fee + grant)
    let out := f.run b [x,y] words space
    have valid := cert.sound b [x,y] words space
    have bound : grant ≤ price.eval (cells (report b x y) - 1) xs := by
      refine Nat.le_trans (f.plan.eval_le b [x,y] words.toList)
        (Nat.le_trans (f.ceiling _ _) (Nat.le_trans (sound _ xs) (price.mono xs ?_)))
      change b.data.size + Borrow.Stream.size [x,y] ≤
        1 + b.capacity + ((1 + x.capacity) + (1 + y.capacity)) - 1
      have := b.fits
      have := x.fits
      have := y.fits
      simp [Borrow.Stream.size]
      omega
    return ⟨commitReceipt x y fee out valid, commit_covers x y fee price short xs out valid
      bound (shortPrice_le _ _ _ _ _ _ _ bound)⟩⟩

variable (xs : Vector Word k) (b x y : Buffer) (s : Nat) (gate : Nat → Except String Unit)

theorem borrowCommit_denied {msg : String}
    (denied : gate (1 + f.decl.params.length +
      f.plan.eval b [x,y] (args.map (Operand.read xs)).toList) = .error msg) :
    (borrowCommit f cert args price sound).run xs (b,x,y) s gate = .error msg := by
  simp only [borrowCommit, denied]; rfl

/-- On success the report retains its original suffix. On short input,
    even the prefix is unchanged. Both readers return in their original
    order and neither exit requires any scratch space. -/
theorem borrowCommit_receipt
    (allowed : gate (1 + f.decl.params.length +
      f.plan.eval b [x,y] (args.map (Operand.read xs)).toList) = .ok ()) :
    let words := args.map (Operand.read xs)
    let grant := f.plan.eval b [x,y] words.toList
    let fee := 1 + f.decl.params.length
    let out := f.run b [x,y] words s
    ∃ receipt, (borrowCommit f cert args price sound).run xs (b,x,y) s gate = .ok receipt ∧
      let u := receipt.val
      u.need = fee + grant ∧ u.work = fee + out.work ∧ u.give = grant - out.work ∧
      u.extra = 0 ∧ u.peak = out.scratch ∧ out.scratch = 0 ∧ u.frames = 1 + f.depth ∧
      out.after.capacity = b.capacity ∧ out.after.data.size = b.data.size ∧
      out.after.data.toList.drop cert.width = b.data.toList.drop cert.width ∧
      if b.data.size < cert.width then
        u.out = Sum.inr (Sum.inl (b,x,y)) ∧ u.work = fee + 2
      else u.out = Sum.inl (out.after,x,y) := by
  intro words grant fee out
  have valid := cert.sound b [x,y] words s
  simp only [borrowCommit, allowed]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, valid.scratch.symm, valid.scratch, rfl,
    valid.capacity, valid.length, valid.suffix, ?_⟩
  split
  · next small =>
    have full : out.result.isFull = true := valid.short.mpr small
    obtain ⟨same, _⟩ := out.unchanged full
    refine ⟨?_, congrArg (fee + ·) (valid.work full)⟩
    · change committed out.result.isFull out.after x y = _
      rw [full, same]; rfl
  · next fits =>
    have ok : out.result.isFull = false := by
      have h : out.result.isFull ≠ true := mt valid.short.mp fits
      simpa using h
    change committed out.result.isFull out.after x y = _
    rw [ok]; rfl

theorem Responsive.borrowCommit (f : Borrow.StreamFn)
    (cert : Borrow.Stream.Commit f.decl f.plan f.limit f.markers f.emits f.depth f.run)
    (args : Vector (Operand k) f.decl.params.length) (price : Time k)
    (sound : ∀ n xs, f.bound.eval n ≤ price.eval n xs) :
    (Code.borrowCommit f cert args price sound).Responsive := by
  intro xs buffers s
  obtain ⟨u, run, need, _⟩ := borrowCommit_receipt f cert args price sound
    xs buffers.1 buffers.2.1 buffers.2.2 s (fun _ => .ok ()) rfl
  refine ⟨u, fun gate allow => ?_⟩
  have pass := allow _ (Nat.le_of_eq need.symm)
  exact Eq.trans (by simp only [Code.borrowCommit]; erw [pass]; rfl) run

end V.Linear.Code
