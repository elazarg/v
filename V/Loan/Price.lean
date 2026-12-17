import V.Loan.Compare
import V.ScalarParse

/-! A common syntax for checked polynomial bounds. -/
namespace V.Loan.Elab
open Scalar Scalar.Parse

private def factor (nested : Parser Bound) : Parser Bound := do
  match ← pop with
  | "n" => return .size
  | "bits" =>
    expect "("
    expect "n"
    expect ")"
    return .depth
  | "(" =>
    let b ← nested
    expect ")"
    return b
  | t =>
    unless t.utf8ByteSize ≤ 20 && t.toList.all Char.isDigit do
      throw s!"expected a nonnegative coefficient, n or bits(n), found '{t}'"
    let some k := t.toNat? | throw "invalid step coefficient"
    return .lit k

private def productTerm (nested : Parser Bound) : Parser Bound := do
  let mut b ← factor nested
  for _ in [:64] do
    unless ← accept "*" do return b
    b := .mul b (← factor nested)
  throw "more than 64 factors in a step bound"

private def polynomial : Nat → Parser Bound
  | 0 => throw "step bound nested too deeply"
  | depth+1 => do
    let term := productTerm (polynomial depth)
    let mut b ← term
    for _ in [:128] do
      unless ← accept "+" do return b
      b := .add b (← term)
    throw "more than 128 terms in a step bound"

/-- Read a size-indexed ceiling in a loan, stream or procedure budget. -/
def ceiling : Parser Bound := do
  let b ← polynomial 32
  unless Compare.affordable b do throw "step bound exceeds polynomial comparison work limit"
  return b

end V.Loan.Elab
