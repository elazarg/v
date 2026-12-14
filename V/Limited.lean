import V.Borrow
import V.LoanPrice

namespace V.Borrow.Tail
open Linear

variable {k : Nat} {room r : Bool}

/-- Keep one length-only budget for all callers. With a literal limit
    it can instead be a constant, even for an arbitrarily long input. -/
private def ceiling : Operand k → Cost
  | .lit w => .lit w.val
  | .param _ => .param

/-- The complementary bound is useful at a call with known arguments. -/
private def other : Operand k → Form k
  | .lit _ => .capacity
  | .param i => .operand (.param i)

private def budget (body : Body k r) (rest : Tail k room r) (limit : Operand k) : Cost :=
  .add (.add (.lit 2) (.mul (ceiling limit) (.lit (1 + body.limit)))) rest.bound

/-- Pay for reading the limit once and for entering the scan. The
    continuation receives the actual updated arguments on exhaustion. -/
private def runLimited (body : Body k r) (rest : Tail k room r) (reverse : Bool)
    (limit : Operand k) (b : Buffer) (args : Vector Word k)
    (h : room = true → b.data.size < b.capacity) :
    {out : TailOut b ((budget body rest limit).eval b.data.size) rest.depth room r //
      out.work ≤ 2 + (other limit).eval b.data.size args * (1 + body.limit) +
        rest.bound.eval b.data.size} :=
  let scan := body.scanUpTo b.data.toVector args reverse (limit.read args).val
  let pass : Body.Pass k b.data.size r := { scan.val with work := 1 + scan.val.work }
  have fits (count : Nat) (hc : min b.data.size (limit.read args).val ≤ count) :
      pass.work ≤ 2 + count * (1 + body.limit) := by
    have := Nat.le_trans scan.property (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) 1)
    exact Nat.le_trans (Nat.add_le_add_left this 1) (by omega)
  have primary := fits ((ceiling limit).eval b.data.size) (by
    cases limit
    · exact Nat.min_le_right _ _
    · exact Nat.min_le_left _ _)
  have secondary := fits ((other limit).eval b.data.size args) (by
    cases limit
    · simp only [other, Form.eval_capacity]; exact Nat.min_le_left _ _
    · simp only [other, Form.eval_operand]; exact Nat.min_le_right _ _)
  let result := rest.resume b h pass ((budget body rest limit).eval b.data.size)
    ⟨Nat.le_trans primary (Nat.le_add_right _ _), fun _ => Nat.add_le_add_right primary _⟩
  ⟨result.val, Nat.le_trans result.property (Nat.add_le_add_right secondary _)⟩

def limited (body : Body k r) (rest : Tail k room r) (reverse : Bool)
    (limit : Operand k) : Tail k room r where
  bound := budget body rest limit
  depth := rest.depth
  run b args h := (runLimited body rest reverse limit b args h).val
  wordBound := do
    let ⟨tail, paid⟩ ← (loanPrice k rest.bound).toOption
    let scan := (Time.const 2).add (.ofForm ((other limit).scale (1 + body.limit)))
    return ⟨scan.add tail, fun b args h => by
      apply Nat.le_trans (runLimited body rest reverse limit b args h).property
      simp only [scan, Time.eval_add, Time.eval_const, Time.eval_ofForm, Form.eval_scale,
        Nat.mul_comm (1 + body.limit)]
      exact Nat.add_le_add_left (paid _ _) _⟩

end V.Borrow.Tail
