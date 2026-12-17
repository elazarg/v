import V.Proof

open V V.Named V.Store

def assign := vproc "assign" from
  "proc assign(saved dst, word value) returns (saved dst) { set dst = value; }"

/--
info: ∀ (dst : Saved) (value : BitVec 32) (free : Nat) (post : assign.api.Output → Prop),
  assign.casesOf (dst, value, ()) free post = post ({ value := value }, ())
-/
#guard_msgs (whitespace := lax) in
#v_cases assign

-- The same equation can still be submitted manually.
example : ∀ (dst : Saved) (value : Word) (free : Nat) (post : assign.api.Output → Prop),
    assign.casesOf (dst, value, ()) free post = post (Saved.mk value, ()) := by
  kernel_rfl

/-- error: expected a V procedure export -/
#guard_msgs in
#v_cases assign.provider

-- Keep the comparison unsigned, use the outer branch's hypothesis,
-- and leave the addition in the same 32-bit word type.
def bump := vproc "bump" from
  "proc bump(saved dst, word x, word y) returns (saved dst) {
     if x < y { if x < y { set dst = x + 1; } }
   }"

/--
info: ∀ (dst : Saved) (x y : BitVec 32) (free : Nat) (post : bump.api.Output → Prop),
  bump.casesOf (dst, x, y, ()) free post = if x < y then post ({ value := x + 1#32 }, ()) else post (dst, ())
-/
#guard_msgs (whitespace := lax) in
#v_cases bump

example : True := by
  fail_if_success v_cases
  trivial

def main : IO Unit := IO.println "V proof commands passed"
