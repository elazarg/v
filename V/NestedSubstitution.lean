import V.LinearStreamLoan
import V.LinearDelivery
import V.Substitution

namespace V.Borrow.Capped
open Linear

/-- The fields available for admission inside an ownership function.
    Work includes any private savings until settlement. -/
structure NestedReceipt where
  full : Bool
  need : Nat
  give : Nat
  work : Nat
  frames : Nat
  capacity : Nat
  peak : Nat

private def destination : loanResult.El → Buffer
  | .inl (b, _) | .inr (.inl (b, _)) => b
  | .inr (.inr impossible) => impossible.elim

def NestedReceipt.read {x : (Port.pair .array .array).El} {space : Nat}
    (u : Owned.Receipt x loanResult.El space) : NestedReceipt :=
  ⟨Sum.isRight u.out, u.need, u.give, u.work, u.frames, (destination u.out).capacity, u.peak⟩

/-- The pool receipt already includes dispatch. Add one tick per operand
    and express the storage peak relative to the incoming destination. -/
def Receipt.nested (p : Receipt) (arity initial : Nat) : NestedReceipt :=
  ⟨p.full, arity + p.need, p.give, arity + p.need - p.give, p.frames,
    p.capacity, p.capacity + p.scratch - initial⟩

variable {k : Nat}

private theorem read_borrow (f : StreamFn) (cert) (checked : f.admission = some cert)
    (markers : f.markers = 0) (emits : f.emits = [1])
    (args : Vector (Operand k) f.decl.params.length) (price : Time k)
    (sound : ∀ n xs, f.bound.eval n ≤ price.eval n xs)
    (xs : Vector Word k) (b src : Buffer) (space : Nat) (gate : Nat → Except String Unit) :
    let p := (observe f b src (args.map (Operand.read xs)) space).nested f.decl.params.length b.capacity
    ((Code.borrowStream f cert checked markers (.inl emits) args price sound).run xs (b, src) space gate).map
      (fun r => NestedReceipt.read r.val) = (gate p.need).map (fun _ => p) := by
  intro p
  let words := args.map (Operand.read xs)
  let grant := f.plan.eval b [src] words.toList
  let out := f.run b [src] words space
  have entry : p.need = 1 + f.decl.params.length + grant := by
    change f.decl.params.length + (1 + grant) = _
    omega
  rw [entry]
  cases test : gate (1 + f.decl.params.length + grant) with
  | error msg =>
    rw [Code.borrowStream_denied f cert checked markers (.inl emits) args price sound xs b src space gate test]
    rfl
  | ok _ =>
    obtain ⟨r, run, need, give, work, _, _, frames, exit⟩ :=
      Code.borrowStream_receipt f cert checked markers (.inl emits) args price sound xs b src space gate test
    rw [run]
    change Except.ok (NestedReceipt.read r.val) = Except.ok p
    have cost : r.val.work = r.val.need - r.val.give := by
      have paid := (f.debit_sound b [src] (args.map (Operand.read xs)) space).2
      omega
    rcases exit with ⟨full, after, peak⟩ | ⟨full, after, peak, _⟩
    all_goals
      simp only [NestedReceipt.read, cost, need, give, frames, after, peak, p, Receipt.nested,
        observe, full, destination, Sum.isRight,
        ← Nat.add_assoc, Nat.add_comm 1 f.decl.params.length]
    obtain ⟨same, scratch⟩ := out.unchanged full
    simp only [out, words] at same scratch
    simp [same, scratch]

variable (decl : ArrayFn) (c : Capped decl.params.length)
  (args : Vector (Operand k) decl.params.length) (price : Time k)
  (sound : ∀ n xs, c.bound.eval n ≤ price.eval n xs)
  (xs : Vector Word k) (b src : Buffer) (space : Nat) (gate : Nat → Except String Unit)

/-- A capped provider can change the word as well as the destination.
    Its published bound and preallocation evidence determine the flow
    before that value is consumed. -/
def wordDelivery (returns : decl.returnsWord = true)
    (spec : StreamContract) (impl : c.Implementation decl.returnsWord) :
    Code k Code.streamInput.El (Code.Delivery Code.streamInput.El (Result true)) :=
  Code.streamLoan (publish decl spec c impl) _ rfl rfl (.inl rfl) args price sound
    (.keepWord returns)

theorem portableWord (returns : decl.returnsWord = true)
    (left right : StreamContract) (first second : c.Implementation decl.returnsWord) :
    Code.Portable (wordDelivery decl c args price sound returns left first)
      (wordDelivery decl c args price sound returns right second) :=
  ⟨rfl,
    .ofResponsive (Code.streamLoan_responsive (publish decl left c first) _ rfl rfl (.inl rfl)
      args price sound (.keepWord returns)),
    .ofResponsive (Code.streamLoan_responsive (publish decl right c second) _ rfl rfl (.inl rfl)
      args price sound (.keepWord returns))⟩

/-- Observe the actual gated ownership code, forgetting the private savings
    and the contents of the borrowed array. -/
def observeNested (spec : StreamContract) (impl : c.Implementation decl.returnsWord) :
    Except String NestedReceipt :=
  let f := publish decl spec c impl
  ((Code.borrowStream f _ rfl rfl (.inl rfl) args price sound).run xs (b, src) space gate).map
    (fun r => NestedReceipt.read r.val)

/-- An arbitrary gate sees the full advertised grant, dispatch and operand fees.
    If it admits the loan, the public shape predicts every admission field. -/
theorem observeNested_eq (spec : StreamContract) (impl : c.Implementation decl.returnsWord) :
    let limit := ((args.map (Operand.read xs)).get c.limit).val
    let p := (c.predict b.data.size b.capacity src.data.size limit space).nested
      decl.params.length b.capacity
    observeNested decl c args price sound xs b src space gate spec impl =
      (gate p.need).map (fun _ => p) := by
  have h := read_borrow (publish decl spec c impl) _ rfl rfl rfl args price sound xs b src space gate
  erw [observe_eq] at h
  exact h

/-- Switching providers preserves the gate error or the public loan receipt.
    Actual spending and the initialized output may differ. -/
theorem substituteNested (left right : StreamContract) (first second : c.Implementation decl.returnsWord) :
    observeNested decl c args price sound xs b src space gate left first =
      observeNested decl c args price sound xs b src space gate right second := by
  rw [observeNested_eq, observeNested_eq]

end V.Borrow.Capped
