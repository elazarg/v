import V.ArrayControl
import V.StreamBlock

/- Regression checks for the production stream branch rule. -/
namespace V.Borrow.Stream.BranchStudy

open V.Borrow.Stream.Step

/-- The review's filter, starting from an expression tree. Read the
    current input and use the ordinary timed expression compiler. -/
private def evenFilter : Except String (Step 0) := do
  let item := fun (name : String) =>
    if name == "x" then (.ok Digit.word : Except String (Digit 0 → Word))
    else .error "unknown variable"
  let test ← compileCondition item (.compare .eq (.bin .mod (.var "x") (.lit 2)) (.lit 0))
  return branch test (.emit (← timedFormula item (.var "x"))) .skip

private def filterExample : Bool :=
  match evenFilter with
  | .error _ => false
  | .ok step =>
    let s : State 0 := ⟨#v[], .empty, 0, 0, 0⟩
    let xs : List Word := [⟨1, by decide⟩, ⟨2, by decide⟩]
    let r := step.scan s xs
    let v := step.forecast s.view xs
    -- Two advances, two six-tick tests, one emit. The first growth
    -- adds one tick to the write pass. No enclosing call costs here.
    step.price == 8 && step.limit == 19 && step.emits == 1 &&
      r.dst.data.map Fin.val == #[2] && r.plan == 16 && r.write == 17 &&
      v.plan == 16 && v.len == 1 && v.cap == 1 && v.peak == 1

#guard filterExample

end V.Borrow.Stream.BranchStudy
