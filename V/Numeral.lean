import Std

/-! Decimal literals for both front ends. Use list recursion so the
kernel can elaborate an embedded V source file. Amounts historically
allow single underscores between digits, while words and coefficients
require uninterrupted decimal digits. Limits count separators as well. -/
namespace V

private def digits (separators : Bool) (value : Nat) (afterDigit : Bool) : List Char → Option Nat
  | [] => if afterDigit then some value else none
  | c :: cs =>
    if c.isDigit then digits separators (value * 10 + (c.toNat - '0'.toNat)) true cs
    else if separators && afterDigit && c == '_' then digits separators value false cs
    else none

def decimal? (s : String) (maxBytes : Nat := 20) (separators := false) : Option Nat := do
  guard (s.utf8ByteSize ≤ maxBytes)
  digits separators 0 false s.toList

end V
