import V.Cases

namespace V

/- The search policy supplies a cut point. Checking it requires no trust in
   the search procedure. The prefix is finite and coefficient comparison
   covers the entire remaining infinite domain. -/
namespace Cost

structure Certificate (a b : Cost) where
  cut : Nat
  sound : ∀ n, a.eval n ≤ b.eval n

/-- Check a proposal, including every size omitted by the shift. -/
def verifyCut (a b : Cost) (cut : Nat) : Option (Certificate a b) :=
  if cut = 0 then
    if h : a.le b then some ⟨0, le_sound h⟩ else none
  else if small : (List.range cut).all (fun n => decide (a.eval n ≤ b.eval n)) then
    if tail : (shift cut a).le (shift cut b) then
      some ⟨cut, fun n => by
        by_cases hn : n < cut
        · exact of_decide_eq_true (List.all_eq_true.mp small n (List.mem_range.mpr hn))
        · have h := le_sound tail (n - cut)
          rwa [eval_shift, eval_shift, Nat.sub_add_cancel (by omega)] at h⟩
    else none
  else none

/-- A bounded search policy. Other producers can supply their own cuts. -/
def defaultCuts : List Nat := [0, 1, 2, 4, 8]

/-- If a caller has a polynomial budget, a bit-length term can be
    conservatively bounded by its argument plus one. Only widen the cost. -/
private def widenBits : Cost → Cost
  | .bits k => .add .param (.lit (k + 1))
  | .add a b => .add a.widenBits b.widenBits
  | .mul a b => .mul a.widenBits b.widenBits
  | c => c

private theorem widen_sound (a : Cost) (n : Nat) : a.eval n ≤ a.widenBits.eval n := by
  induction a with
  | bits k => simpa [eval, widenBits, Nat.add_assoc] using Nat.add_le_add_right (Nat.log2_le_self (n + k)) 1
  | add _ _ ha hb => exact Nat.add_le_add ha hb
  | mul _ _ ha hb => exact Nat.mul_le_mul ha hb
  | _ => exact Nat.le_refl _

def proveBound (a b : Cost) (cuts : List Nat := defaultCuts) : Option (Certificate a b) := do
  if let some proof := cuts.findSome? (verifyCut a b) then return proof
  let proof ← cuts.findSome? (verifyCut a.widenBits b)
  return ⟨proof.cut, fun n => Nat.le_trans (widen_sound a n) (proof.sound n)⟩

/-- A violation concerns the inferred estimate. A conservative estimate
    may exceed the actual cost of every execution at this size. -/
def boundFailure (a b : Cost) : String :=
  let msg := s!"cannot prove {a.pretty} ≤ {b.pretty} by coefficient comparison"
  match (List.range (defaultCuts.foldl max 0 + 1)).find? (fun n => a.eval n > b.eval n) with
  | some n => s!"{msg} (at n={n}, estimate {a.eval n} exceeds limit {b.eval n})"
  | none => s!"{msg} (unresolved after shifts {defaultCuts})"

end Cost

def Cases.proveBound (a b : Cases) :
    Except String (PLift (∀ n x, a.eval n x ≤ b.eval n x)) := do
  let some z := a.zero.proveBound b.zero
    | throw ((if a.uniform && b.uniform then "" else "zero register: ") ++ a.zero.boundFailure b.zero)
  let some p := a.pos.proveBound b.pos
    | throw s!"positive register: {a.pos.boundFailure b.pos}"
  return ⟨fun n x => by
    unfold Cases.eval Split.get
    split
    · exact z.sound n
    · exact p.sound n⟩

end V
