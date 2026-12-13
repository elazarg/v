import V.PoolCall
import V.TransferCore

namespace V

/-- Reads are non-consuming. A scalar cannot be obtained by unwrapping
    an opaque owner or borrowing a queue as a buffer. -/
def Store.readWord (s : Store) (name : String) : Except String Word := do
  let t ← s.take name
  let .word w := t.asset | throw s!"'{name}' is not a word"
  return w

def PoolArg.read (s : Store) : PoolArg → Except String Nat
  | .lit n => .ok n
  | .word name => (s.readWord name).map Fin.val

/-- Lengths and intermediate counts are exact naturals. Check the range
    at the word boundary after division and clipping. -/
def PoolExpr.eval (s : Store) : PoolExpr → Except String Nat
  | .lit n => .ok n
  | .var name => (s.readWord name).map Fin.val
  | .length name => do
    let t ← s.take name
    let .buffer b := t.asset | throw s!"'{name}' is not an array"
    return b.data.size
  | .min a b => return Nat.min (← a.eval s) (← b.eval s)
  | .div a d => do
    if d == 0 then throw "count division requires a positive divisor"
    return (← a.eval s) / d

def PoolExpr.toWord (s : Store) (expr : PoolExpr) : Except String Word := do
  let n ← expr.eval s
  let some w := Word.ofNat? n | throw s!"pool expression {n} exceeds 4294967295"
  return w

theorem PoolExpr.toWord_exact (s : Store) (expr : PoolExpr) (w : Word)
    (ok : expr.toWord s = .ok w) : expr.eval s = .ok w.val := by
  cases h : expr.eval s with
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

def assignWord (s : Store) (name : String) (expr : PoolExpr) : Except String (Transfer s) := do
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

def compareCount (s : Store) (expr : PoolExpr) (value : Nat) : Except String (Transfer s) := do
  let n ← expr.eval s
  let hit := n == value
  let cost := expr.cost + 1
  return {
    after := s
    need := cost, give := 0, work := cost
    result := some ⟨hit.toNat, by cases hit <;> decide⟩
    settle := fun _ => ⟨s!"if {n} == {value} -> {hit}", 0, cost, rfl⟩
    balance := by simp }

end Pool
end V
