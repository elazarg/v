import V.ArrayRoutine
import V.LinearBind

namespace V.Linear.Code
open Owned

variable {k j : Nat} {r : Bool} (p : Borrow.Tail j false r)

/-- A fixed tail cannot refuse. Return its typed result with the receipt
    from the same execution, before choosing whether to keep the word. -/
private def loanReceipt (b : Buffer) (words : Vector Word j) (space : Nat) :
    Borrow.Result r × Receipt b Buffer space :=
  let limit := p.bound.eval b.data.size
  let out := p.run b words (by simp)
  (out.result, ⟨out.after, 1 + j + limit, limit - out.work, 1 + j + out.work, 0, 1 + p.depth,
    by have paid : out.work ≤ limit := out.paid; simp [held, Nat.add_assoc, Nat.add_sub_of_le paid],
    by simp [cells, out.capacity], Nat.zero_le _, 0, Nat.zero_le _⟩)

private def loanFlow (price : Time k) : Flow k :=
  let cost := (Time.const (1 + j)).add price
  .one (e := { grant := .single cost, debit := cost, depth := 1 + p.depth, facts.stable := true })

variable (args : Vector (Operand k) j) (price : Time k)
  (sound : ∀ n xs, p.bound.eval n ≤ price.eval n xs)

include sound in
private theorem loan_covers (xs : Vector Word k) (b : Buffer) (words : Vector Word j) (space : Nat) :
    (loanFlow p price).Covers xs (loanReceipt p b words space).2 := by
  have bound := Nat.le_trans (sound _ xs) (price.mono xs b.fits)
  obtain ⟨len, cap⟩ := (Borrow.Routine.fixed_receipt p b words space).2.2
  simp only [Borrow.Routine.code, Borrow.Program.plain] at len cap
  refine ⟨_, _, List.mem_cons_self, Path.same_capacity cap len, ?_, ?_⟩
  · simp [Effect.Covers, loanReceipt, cells, cap] <;> omega
  · simp [Facts.Holds, loanReceipt, room, available, cap, len]

variable (xs : Vector Word k) (b : Buffer) (space : Nat) (gate : Nat → Except String Unit)

/-- Both loan forms check the full published price at the actual length
    before entering the helper. -/
private def runLoan : Except String (Borrow.Result r ×
    {u : Receipt b Buffer space // (loanFlow p price).Covers xs u}) := do
  gate (1 + j + p.bound.eval b.data.size)
  let words := args.map (Operand.read xs)
  let receipt := loanReceipt p b words space
  return (receipt.1, ⟨receipt.2, loan_covers p price sound xs b words space⟩)

def borrowFixed : Body k .array .array :=
  ⟨loanFlow p price, fun env buf free check =>
    (runLoan p args price sound env buf free check).map Prod.snd⟩

/-- Bind one immutable word after the helper returns. No second scan or
    owner copy. The symbolic continuation admits every possible word. -/
def borrowFixedInto {dest : Port} (helper : Borrow.Tail j false true)
    (operands : Vector (Operand k) j) (cost : Time k)
    (covers : ∀ n env, helper.bound.eval n ≤ cost.eval n env)
    (body : Body (k+1) .array dest) : Body k .array dest :=
  ⟨(loanFlow helper cost).seq ((body.flow.closeWord wordLimit).charge 0), fun env buf free check => do
    let (result, receipt) ← runLoan helper operands cost covers env buf free check
    let .word w := result
    runNext receipt (bindWord (fun _ _ => w) wordLimit (fun ys _ => withinLimit w ys) 1 body) check⟩

theorem borrowFixed_denied {msg : String}
    (denied : gate (1 + j + p.bound.eval b.data.size) = .error msg) :
    (borrowFixed p args price sound).run xs b space gate = .error msg := by
  simp only [borrowFixed, runLoan, denied]; rfl

/-- A successful loan returns exactly the helper's buffer and unused work.
    Length and capacity suffice to preserve room at every total allowance. -/
theorem borrowFixed_receipt
    (allowed : gate (1 + j + p.bound.eval b.data.size) = .ok ()) :
    let out := (Borrow.Routine.fixed p).code.run b (args.map (Operand.read xs)) space
    ∃ receipt, (borrowFixed p args price sound).run xs b space gate = .ok receipt ∧
      let u : Receipt b Buffer space := receipt.val
      u.out = out.after ∧ u.need = 1 + j + p.bound.eval b.data.size ∧
      u.work = 1 + j + out.work ∧ u.give = out.refund ∧
      u.frames = 1 + p.depth ∧ u.peak = 0 ∧ u.out.data.size = b.data.size ∧
      u.out.capacity = b.capacity ∧ room u.out = room b := by
  obtain ⟨len, cap⟩ := (Borrow.Routine.fixed_receipt p b (args.map (Operand.read xs)) space).2.2
  simp only [borrowFixed, runLoan, allowed]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, cap, ?_⟩
  funext total
  simp only [Borrow.Routine.code, Borrow.Program.plain] at len cap
  simp [loanReceipt, room, available, len, cap]

/-- Keeping the result has exactly the gates and effects of the ordinary
    loan followed by a one-step binding of the returned word. This is
    a specification. The implementation evaluates the helper once. -/
theorem borrowFixedInto_run {dest : Port} (helper : Borrow.Tail j false true)
    (covers : ∀ n env, helper.bound.eval n ≤ price.eval n env)
    (body : Body (k+1) .array dest) :
    (borrowFixedInto helper args price covers body).run xs b space gate = (do
      let u ← (borrowFixed helper args price covers).run xs b space gate
      let .word w := (helper.run b (args.map (Operand.read xs)) (by simp)).result
      runNext u (bindWord (fun _ _ => w) wordLimit (fun ys _ => withinLimit w ys) 1 body) gate) := by
  cases entry : gate (1 + j + helper.bound.eval b.data.size) <;>
    simp only [borrowFixedInto, borrowFixed, runLoan, entry] <;> rfl

end V.Linear.Code
