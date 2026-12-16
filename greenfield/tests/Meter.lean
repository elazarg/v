import V2.Borrow

/-! Compare the path meter with executable reference receipts on small
inputs. The large live branches are only run with a small allowance. -/

open V2
open Scalar (Word)

private def kernel (src : String) : IO Loan.Func := do
  let "fn" :: tokens ← IO.ofExcept (Scalar.lex src) | throw (IO.userError "expected fn")
  let (f,rest) ← IO.ofExcept (Loan.parse [] [] tokens)
  unless rest.isEmpty do throw (IO.userError "trailing kernel tokens")
  return f

private def stream (src : String) : IO Stream.Func := do
  let "stream" :: tokens ← IO.ofExcept (Scalar.lex src) | throw (IO.userError "expected stream")
  let (f,rest) ← IO.ofExcept (Stream.parse [] tokens)
  unless rest.isEmpty do throw (IO.userError "trailing stream tokens")
  return f

private def exactCharge (label : String) (work : Nat) (meter : Nat → Bool) : IO Unit := do
  unless meter work && meter (work+1) do
    throw (IO.userError s!"{label} refused its actual charge {work}")
  if work > 0 && meter (work-1) then
    throw (IO.userError s!"{label} accepted less than {work} steps")

private def small : IO Unit := do
  let edit ← kernel "fn bump(mut array a, word cap) steps infer {
    for x in a { if x > cap { set x = x + 1; } }
  }"
  let emit ← stream "stream keep(mut array dst, array src, word cap) steps infer {
    for x in src { if x > cap { emit dst x; } }
  }"
  let values : List (List Word) := [[], [0], [7], [1, 5, 7, 1]]
  for xs in values do
    for cap in [0, 4, 7] do
      let editWork := (edit.execute xs [] [cap]).2.steps.peak
      exactCharge "bump" editWork (edit.fitsSteps xs [] [cap])
      let emitWork := (emit.pass [xs] [cap]).2.steps.peak
      exactCharge "keep" emitWork (emit.fitsSteps [xs] [cap])

private def skipped : IO Unit := do
  let xs := List.replicate 600 (1 : Word)
  let edit ← kernel "fn k(mut array a, word go) steps infer {
    if go { for i in 0 .. len(a) { for j in 0 .. len(a) {} } }
  }"
  let emit ← stream "stream outer(mut array dst, array src, word go) steps infer {
    if go { for i in src { for j in src { emit dst j; } } } else { emit dst 42; }
  }"
  unless edit.cost xs.length > 250000 && emit.cost xs.length > 250000 do
    throw (IO.userError "the branch tests must exceed the default per-edit work limit")
  exactCharge "skipped kernel" 2 (edit.fitsSteps xs [] [0])
  exactCharge "skipped stream" 4 (emit.fitsSteps [xs] [0])
  if edit.fitsSteps xs [] [1] 5000 || emit.fitsSteps [xs] [1] 5000 then
    throw (IO.userError "an unfunded live quadratic branch entered the program")

def main : IO Unit := do
  small
  skipped
  IO.println "Loan and stream step meters passed"
