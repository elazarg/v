import V.WordExpr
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

def Expr.readArg (s : Store) : Expr → Except String Nat
  | .lit n => .ok n  -- resolution checks immediate ranges, even on skipped paths
  | expr => (expr.toWord s).map Fin.val

theorem Expr.toWord_exact (s : Store) (expr : Expr) (w : Word)
    (ok : expr.toWord s = .ok w) : expr.evalPool s = .ok w.val := by
  cases h : expr.evalPool s with
  | error => simp [toWord, h, Bind.bind, Except.bind] at ok
  | ok n =>
    by_cases fits : n < radix <;> simp [toWord, h, Bind.bind, Except.bind, Word.ofNat?, fits] at ok
    cases ok
    rfl

namespace Pool

/-- Prefixing argument reads changes neither the chosen exit nor the
    returned credit. The preflight checks the same combined reservation. -/
def Transfer.withReads {s : Store} (t : Transfer s) (reads : Nat) : Transfer s :=
  { t with
    need := reads + t.need
    allowance := t.allowance.map (·.withReads reads)
    work := reads + t.work
    settle := fun _ =>
      let receipt := t.settle ()
      let message := if reads == 0 then receipt.message else s!"{receipt.message} reads={reads}"
      ⟨message, receipt.extra, reads + receipt.spent, by have := receipt.accounted; omega⟩
    balance := by have := t.balance; omega }

theorem Transfer.reads_accounted {s : Store} (t : Transfer s) (reads : Nat) :
    let call := t.withReads reads
    call.need = reads + t.need ∧ call.give = t.give ∧
    (call.settle ()).spent = reads + (t.settle ()).spent ∧
    call.after = t.after ∧ call.full = t.full ∧ call.result = t.result :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A new binding has one cell. Assignment reuses that cell. -/
def bindWord (s : Store) (name : String) (w : Word) (cost : Nat := 1) :
    Except String (Transfer s) :=
  if fresh : s.Fresh name then
    .ok {
      after := s.put name (.word w) fresh
      need := cost, give := 0, work := cost
      settle := fun _ => ⟨s!"word {name} value={w.val}", 0, cost, rfl⟩
      balance := by simp [Store.held, Asset.held] }
  else .error s!"handle '{name}' is already live"

def assignWord (s : Store) (name : String) (expr : Expr) : Except String (Transfer s) := do
  let t ← s.take name
  match h : t.asset with
  | .word _ =>
    let w ← expr.toWord s
    let cost := expr.cost + 1
    return {
      after := t.rest.put name (.word w) t.gone
      need := cost, give := 0, work := cost
      settle := fun _ => ⟨s!"set {name} value={w.val}", 0, cost, rfl⟩
      balance := by rw [t.held_eq, h]; simp [Store.held, Asset.held] }
  | _ => throw s!"'{name}' is not a word"

/-- Immediate equality or inequality is the original exact count test. A computed
    condition evaluates a word and tests it for nonzero. -/
def conditionCost : Expr → Nat
  | .compare .eq lhs (.lit _) | .compare .ne lhs (.lit _) => lhs.cost + 1
  | test => test.cost + 1

def testCondition (s : Store) (test : Expr) : Except String (Transfer s) := do
  let cost := conditionCost test
  let (hit, description) ← match test with
    | .compare .eq lhs (.lit value) => do
      let n ← lhs.evalPool s
      pure (n == value, s!"{n} == {value}")
    | .compare .ne lhs (.lit value) => do
      let n ← lhs.evalPool s
      pure (n != value, s!"{n} != {value}")
    | _ => do
      let w ← test.toWord s
      pure (w.val != 0, s!"{w.val} != 0")
  return {
    after := s
    need := cost, give := 0, work := cost
    result := some ⟨hit.toNat, by cases hit <;> decide⟩
    settle := fun _ => ⟨s!"if {description} -> {hit}", 0, cost, rfl⟩
    balance := by simp }

end Pool
end V
