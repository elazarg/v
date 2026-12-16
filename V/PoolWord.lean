import V.WordTime
import V.PoolCall
import V.TransferCore

namespace V

/-- Reads are non-consuming. A scalar cannot be obtained by unwrapping
    an opaque owner or borrowing a queue as a buffer. -/
def Store.readWord (s : Store) (name : String) : Except String Word := do
  let t ← s.take name
  let .word w := t.asset | throw s!"'{name}' is not a word"
  return w

private def poolContext (s : Store) : ScalarContext Nat Word where
  literal := .ok
  variableRef name := (s.readWord name).map Fin.val
  length name := do
    let t ← s.take name
    let .buffer b := t.asset | throw s!"'{name}' is not an array"
    return b.data.size
  minimum := Nat.min
  quotient n d := .ok (n / d)
  asWord n := do
    let some w := Word.ofNat? n | throw s!"word operand {n} exceeds 4294967295"
    return w
  binary op x y := (op.evalWord x y).val
  compare op x y := (op.evalWord x y).val
  select c x y := (Word.select c x y).val
  invoke code args := (code.read args).val

def Expr.evalPool (s : Store) (expr : Expr) : Except String Nat :=
  expr.scalar (poolContext s)

def Expr.toWord (s : Store) (expr : Expr) : Except String Word := do
  let n ← expr.evalPool s
  let some w := Word.ofNat? n | throw s!"pool expression {n} exceeds 4294967295"
  return w

def Expr.timedPool (s : Store) (expr : Expr) : Except String (Timed Word expr.cost) := do
  let run ← expr.timed (ρ := Unit) fun e => do
    let w ← e.toWord s
    return fun _ => w
  return run ()

/-- The pool can push a natural count onto a queue. A computed call
    argument must also fit a word. Immediate validation belongs to linking. -/
def Expr.readOperand (s : Store) (expr : Expr) (wordRequired : Bool) :
    Except String (Timed Nat expr.readCost) := do
  if h : expr.variableCost then
    have same : expr.readCost = expr.cost := by
      cases expr <;> first | rfl | simp [Expr.variableCost] at h
    let r ← expr.timedPool s
    return ⟨r.val.val, r.spent, same.symm ▸ r.paid⟩
  let n ← match expr with
    | .lit n => pure n
    | _ => if wordRequired then (expr.toWord s).map Fin.val else expr.evalPool s
  return .full n expr.readCost

def Expr.readArgs (s : Store) : (args : List Expr) →
    Except String (Timed (List Nat) (args.map Expr.readCost).sum)
  | [] => .ok (.full [] 0)
  | e :: es => do
    let x ← e.readOperand s true
    let rest ← Expr.readArgs s es
    return x.bind fun w => rest.map (w :: ·)

theorem Expr.toWord_exact (s : Store) (expr : Expr) (w : Word)
    (ok : expr.toWord s = .ok w) : expr.evalPool s = .ok w.val := by
  cases h : expr.evalPool s with
  | error => simp [toWord, h, Bind.bind, Except.bind] at ok
  | ok n =>
    by_cases fits : n < radix <;> simp [toWord, h, Bind.bind, Except.bind, Word.ofNat?, fits] at ok
    cases ok
    rfl

namespace Pool

/-- Reserve all argument reads at every gate. The continuation can
    spend the callee's guaranteed refund. Only settlement sees the
    difference between the read allowance and the actual work. -/
def Transfer.withReads {s : Store} (t : Transfer s) (args : Timed α reads) : Transfer s :=
  { t with
    need := reads + t.need
    allowance := t.allowance.map (·.withReads reads)
    work := reads + t.work
    settle := fun _ =>
      let receipt := t.settle ()
      let saved := reads - args.spent
      let message := if reads == 0 then receipt.message else s!"{receipt.message} reads={reads}"
      let message := if saved == 0 then message else s!"{message} read_spent={args.spent} read_returned={saved}"
      ⟨message, saved + receipt.extra, args.spent + receipt.spent, by
        have := receipt.accounted
        have := args.paid
        omega, receipt.scalar⟩
    balance := by have := t.balance; omega }

theorem Transfer.reads_accounted {s : Store} (t : Transfer s) (args : Timed α reads) :
    let call := t.withReads args
    call.need = reads + t.need ∧ call.give = t.give ∧
    (call.settle ()).spent = args.spent + (t.settle ()).spent ∧
    (call.settle ()).extra = reads - args.spent + (t.settle ()).extra ∧
    call.after = t.after ∧ call.full = t.full ∧ call.result = t.result :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def settleWord (r : Timed α cost) (msg : String) : Settlement cost :=
  ⟨msg, cost - r.spent, r.spent, Nat.add_sub_of_le r.paid, none⟩

/-- A new binding has one cell. Assignment reuses that cell. -/
def bindTimedWord (s : Store) (name : String) (r : Timed Word cost) :
    Except String (Transfer s) :=
  if fresh : s.Fresh name then
    .ok {
      after := s.put name (.word r.val) fresh
      need := cost, give := 0, work := cost
      settle := fun _ => settleWord r s!"word {name} value={r.val.val}"
      balance := by simp [Store.held, Asset.held] }
  else .error s!"handle '{name}' is already live"

def bindWord (s : Store) (name : String) (w : Word) (cost : Nat := 1) :
    Except String (Transfer s) :=
  bindTimedWord s name (.full w cost)

def assignWord (s : Store) (name : String) (expr : Expr) : Except String (Transfer s) := do
  let t ← s.take name
  match h : t.asset with
  | .word _ =>
    let r := (← expr.timedPool s).add 1
    let cost := expr.cost + 1
    return {
      after := t.rest.put name (.word r.val) t.gone
      need := cost, give := 0, work := cost
      settle := fun _ => settleWord r s!"set {name} value={r.val.val}"
      balance := by rw [t.held_eq, h]; simp [Store.held, Asset.held] }
  | _ => throw s!"'{name}' is not a word"

/-- Immediate equality or inequality is the original exact count test. A computed
    condition evaluates a word and tests it for nonzero. -/
private def conditionParts : Expr → Expr × Option (Bool × Nat)
  | .compare .eq lhs (.lit n) => (lhs, some (true, n))
  | .compare .ne lhs (.lit n) => (lhs, some (false, n))
  | test => (test, none)

def conditionCost (test : Expr) := (conditionParts test).1.cost + 1

private def evalTest (s : Store) (lhs : Expr) (immediate : Option (Bool × Nat)) :
    Except String (Timed (Bool × String) (lhs.cost + 1)) := do
  let x : Timed Nat lhs.cost ←
    if immediate.isSome && !lhs.variableCost then
      pure (Timed.full (← lhs.evalPool s) lhs.cost)
    else
      pure ((← lhs.timedPool s).map Fin.val)
  let compare := fun (v : Nat) => match immediate with
    | some (true, n) => (v == n, s!"{v} == {n}")
    | some (false, n) => (v != n, s!"{v} != {n}")
    | none => (v != 0, s!"{v} != 0")
  return (x.map compare).add 1

def testCondition (s : Store) (test : Expr) : Except String (Transfer s) := do
  let cost := conditionCost test
  let parts := conditionParts test
  let r ← evalTest s parts.1 parts.2
  let (hit, description) := r.val
  return {
    after := s
    need := cost, give := 0, work := cost
    result := some ⟨hit.toNat, by cases hit <;> decide⟩
    settle := fun _ => settleWord r s!"if {description} -> {hit}"
    balance := by simp }

end Pool
end V
