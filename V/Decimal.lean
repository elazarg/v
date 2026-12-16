namespace V

/-- Check the spelling and bound conversion work before constructing a bignum. -/
def decimalLimit := 4096

def decimal? (s : String) : Option Nat :=
  if s.utf8ByteSize ≤ decimalLimit && s.toList.all Char.isDigit then s.toNat? else none

end V
