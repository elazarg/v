import V.LinearDelivery

namespace V.Linear.Code
open Owned

variable {k j : Nat} {r : Bool} (p : Borrow.Tail j false r)

/-- A fixed tail cannot refuse. Return its typed result with the receipt
    from the same execution, before choosing whether to keep the word. -/
private def loanReceipt (b : Buffer) (words : Vector Word j) (space : Nat) :
    Borrow.Result r × Receipt b Buffer space :=
  let limit := p.quote b.data.size words
  let out := p.run b words (by simp)
  (out.result, ⟨out.after, 1 + j + limit, limit - out.work, 1 + j + out.work, 0, 1 + p.depth,
    by have paid : out.work ≤ limit := p.quotePaid b words (by simp); simp [held, Nat.add_assoc, Nat.add_sub_of_le paid],
    by simp [cells, out.capacity], Nat.zero_le _, 0, Nat.zero_le _⟩)

private def loanFlow (price : Time k) : Flow k :=
  let cost := (Time.const (1 + j)).add price
  .one (e := { grant := .single cost, debit := cost, depth := 1 + p.depth, facts.stable := true })

variable (args : Vector (Operand k) j) (price : Time k)
  (sound : ∀ n xs, p.quote n (args.map (Operand.read xs)) ≤ price.eval n xs)

include sound in
private theorem loan_covers (xs : Vector Word k) (b : Buffer) (space : Nat) :
    (loanFlow p price).Covers xs (loanReceipt p b (args.map (Operand.read xs)) space).2 := by
  let words := args.map (Operand.read xs)
  have bound := Nat.le_trans (sound _ xs) (price.mono xs b.fits)
  obtain ⟨len, cap⟩ := (Borrow.Routine.fixed_receipt p b words space).2.2
  simp only [Borrow.Routine.code, Borrow.Program.plain, words] at len cap
  refine ⟨_, _, List.mem_cons_self, Path.same_capacity cap len, ?_, ?_⟩
  · simp [Effect.Covers, loanReceipt, cells, cap] <;> omega
  · simp [Facts.Holds, loanReceipt, room, available, cap, len]

variable (xs : Vector Word k) (b : Buffer) (space : Nat) (gate : Nat → Except String Unit)

/-- Both loan forms check the full published price at the actual length
    before entering the helper. -/
private def runLoan : Except String (Borrow.Result r ×
    {u : Receipt b Buffer space // (loanFlow p price).Covers xs u}) := do
  let words := args.map (Operand.read xs)
  gate (1 + j + p.quote b.data.size words)
  let receipt := loanReceipt p b words space
  return (receipt.1, ⟨receipt.2, loan_covers p args price sound xs b space⟩)

def fixedLoan : WithResult k .array .array (Borrow.Result r) :=
  ⟨loanFlow p price, runLoan p args price sound⟩

def borrowFixed : Body k .array .array :=
  (fixedLoan p args price sound).discard

def borrowFixedInto {dest : Port} (helper : Borrow.Tail j false true)
    (operands : Vector (Operand k) j) (cost : Time k)
    (covers : ∀ n env, helper.quote n (operands.map (Operand.read env)) ≤ cost.eval n env)
    (body : Body (k+1) .array dest) : Body k .array dest :=
  (fixedLoan helper operands cost covers).deliver.seq (receive body)

theorem borrowFixed_denied {msg : String}
    (denied : gate (1 + j + p.quote b.data.size (args.map (Operand.read xs))) = .error msg) :
    (borrowFixed p args price sound).run xs b space gate = .error msg := by
  simp only [borrowFixed, WithResult.discard, fixedLoan, runLoan, denied]; rfl

/-- A successful loan returns exactly the helper's buffer and unused work.
    Length and capacity suffice to preserve room at every total allowance. -/
theorem borrowFixed_receipt
    (allowed : gate (1 + j + p.quote b.data.size (args.map (Operand.read xs))) = .ok ()) :
    let out := (Borrow.Routine.fixed p).code.run b (args.map (Operand.read xs)) space
    ∃ receipt, (borrowFixed p args price sound).run xs b space gate = .ok receipt ∧
      let u : Receipt b Buffer space := receipt.val
      u.out = out.after ∧ u.need = 1 + j + p.quote b.data.size (args.map (Operand.read xs)) ∧
      u.work = 1 + j + out.work ∧ u.give = p.quote b.data.size (args.map (Operand.read xs)) - out.work ∧
      u.frames = 1 + p.depth ∧ u.peak = 0 ∧ u.out.data.size = b.data.size ∧
      u.out.capacity = b.capacity ∧ room u.out = room b ∧ u.extra = 0 := by
  obtain ⟨len, cap⟩ := (Borrow.Routine.fixed_receipt p b (args.map (Operand.read xs)) space).2.2
  simp only [borrowFixed, WithResult.discard, fixedLoan, runLoan, allowed]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, cap, ?_, rfl⟩
  funext total
  simp only [Borrow.Routine.code, Borrow.Program.plain] at len cap
  simp [loanReceipt, room, available, len, cap]

/-- Keeping the result has exactly the gates and effects of the ordinary
    loan followed by a one-step binding of the returned word. This is
    a specification. The implementation evaluates the helper once. -/
theorem borrowFixedInto_run {dest : Port} (helper : Borrow.Tail j false true)
    (covers : ∀ n env, helper.quote n (args.map (Operand.read env)) ≤ price.eval n env)
    (body : Body (k+1) .array dest) :
    (borrowFixedInto helper args price covers body).run xs b space gate = (do
      let u ← (borrowFixed helper args price covers).run xs b space gate
      let .word w := (helper.run b (args.map (Operand.read xs)) (by simp)).result
      runNext u (bindWord (fun _ _ => w) wordLimit (fun ys _ => withinLimit w ys) 1 body) gate) := by
  cases entry : gate (1 + j + helper.quote b.data.size (args.map (Operand.read xs))) <;>
    simp only [borrowFixedInto, seq, WithResult.deliver, borrowFixed, WithResult.discard, fixedLoan,
      runLoan, entry, bind, Except.bind, pure, Except.pure, Except.map, runNext, receive, loanReceipt]
  all_goals try rfl
  cases hr : (helper.run b (args.map (Operand.read xs)) (by simp)).result with
  | word w =>
    dsimp only
    generalize hrun : (bindWord (fun _ _ => w) wordLimit (fun ys _ => withinLimit w ys) 1 body).run xs _ _ _ = t
    cases t <;> erw [hrun] <;> rfl

theorem fixedLoan_responsive :
    (fixedLoan p args price sound).Responsive := by
  intro env x s
  let out := loanReceipt p x (args.map (Operand.read env)) s
  refine ⟨out.1, ⟨out.2, loan_covers p args price sound env x s⟩, ?_⟩
  intro check allow
  have entry := allow _ (Nat.le_refl _)
  simp only [fixedLoan, runLoan]
  erw [entry]
  rfl

theorem fixedLoan_flow {q : Borrow.Tail j false r}
    (other : ∀ n env, q.quote n (args.map (Operand.read env)) ≤ price.eval n env)
    (depth : q.depth = p.depth) :
    (fixedLoan p args price sound).flow = (fixedLoan q args price other).flow := by
  simp only [fixedLoan, loanFlow, depth]

theorem fixedLoan_delivers :
    ((fixedLoan p args price sound).deliver.run xs b space (fun _ => .ok ())).map
      (fun u => u.val.out) =
    let t := p.run b (args.map (Operand.read xs)) (by simp)
    .ok ⟨t.after, t.result⟩ := rfl

theorem Responsive.borrowFixed : (Code.borrowFixed p args price sound).Responsive :=
  (fixedLoan_responsive p args price sound).discard

/-- A fixed helper has a single exit. Restore the siblings beside its
    scalar without introducing a match or a new allocation. -/
def deliverFixedAt (path : List Bool) (a input : Port) {r : Bool} (returns : r = true)
    (step : WithResult k input input (Borrow.Result r)) (ready : step.Responsive) :
    Except String {g : Code k a.El (Delivered a.El (Borrow.Result true)) // g.Responsive} := do
  let loan ← focusLoan input (F := fun p => {g : WithResult k p p (Borrow.Result r) // g.Responsive})
    ⟨step, ready⟩
    (fun _ _ sub => ⟨_, sub.property.first.step⟩)
    (fun _ _ sub => ⟨_, sub.property.second.step⟩) path a
  return returns ▸ ⟨_, loan.property.deliver⟩

def deliverFixed (path : List Bool) (a : Port) (helper : Borrow.Tail j false true)
    (operands : Vector (Operand k) j) (cost : Time k)
    (covers : ∀ n env, helper.quote n (operands.map (Operand.read env)) ≤ cost.eval n env) :
    Except String {g : Code k a.El (Delivered a.El (Borrow.Result true)) // g.Responsive} :=
  deliverFixedAt path a .array rfl _ (fixedLoan_responsive helper operands cost covers)

end V.Linear.Code
