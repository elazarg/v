import V2.Replace

open V2.Modules

private def lib (src : String) : IO Library := do
  let ts ← IO.ofExcept (V2.Scalar.lex src)
  let (fns, []) ← IO.ofExcept (parse {} ts) | throw (IO.userError "expected library")
  return fns

private def reject (old new reason : String) : IO Unit := do
  let .error msg := against (← lib new) (← lib old) | throw (IO.userError s!"missed {reason}")
  unless msg.contains reason do throw (IO.userError s!"expected {reason}, got {msg}")

private def word := "fn w(word x) returns word steps infer ensures result <= 7 {
  return min(x, 7);
}"
private def loan := "fn l(mut array a) steps infer {
  for x in a { set x = x + 1; }
}"
private def stream := "stream s(mut array d, array a) steps infer {
  for x in a { let y = x + 1 + 2; emit d y; }
}"

def main : IO Unit := do
  let spec ← lib (word ++ loan ++ stream)
  let impl ← lib "
    fn w(word y) returns word steps at_most 7 ensures result <= 1 { return 1; }
    fn l(mut array b) steps infer { for x in b { set x = 0; } }
    stream s(mut array out, array src) steps infer { for x in src { emit out x; } }
    fn extra() returns word steps infer { return 10; }
  "
  let msg ← IO.ofExcept (against impl spec)
  unless msg.contains "3 exports" do throw (IO.userError msg)
  -- Resource and range guarantees permit changes to the actual word.
  let [w] := spec.words | throw (IO.userError "missing w")
  let a :: _ := impl.words | throw (IO.userError "missing replacement")
  unless w.eval [3] == 3 && a.eval [3] == 1 do throw (IO.userError "unexpected outputs")
  reject word "" "missing"
  reject word "fn w(mut array d) steps infer {}" "word function"
  reject word "fn w() returns word steps infer { return 0; }" "arity"
  reject word "fn w(word y) returns word steps infer { return 0; }" "result bound"
  reject word "fn w(word y) returns word steps infer ensures result <= 7 {
    return min(y + 1, 7);
  }" "price"
  reject loan "fn l(mut array b, array reader) steps infer {}" "signature"
  reject loan "fn l(mut array b, word x) steps infer {}" "signature"
  reject loan "fn l(mut array b) returns word steps infer { return 0; }" "signature"
  reject loan "fn l(mut array b) steps infer { for x in b { set x = x + 1 + 2; } }" "price"
  reject "fn f(mut array a) steps infer { let x = 1; }"
    "fn f(mut array a) steps infer { for x in a { set x = 0; } }" "price"
  reject stream "stream s(mut array d, word x) steps infer {}" "signature"
  reject stream "stream s(mut array d, array a) returns word steps infer { return 0; }" "signature"
  reject stream "stream s(mut array d, array a) steps infer {
    for x in a { emit d x; emit d x; }
  }" "width"
  reject stream "stream s(mut array d, array a) steps infer {
    for x in a { emit d x + 1 + 2 + 3 + 4; }
  }" "pass price"
  let nested := "stream s(mut array d, array a) steps infer {
    for x in a { for y in a { emit d x; emit d y; } }
  }"
  let grouped := "stream s(mut array d, array a) steps infer {
    for x in a { for y in a { emit d x; } }
  }"
  discard <| IO.ofExcept (against (← lib grouped) (← lib nested))
  reject grouped nested "pass price"
  unless Replacement.formulaFits (.worst (.affine 4 0) (.affine 0 50))
      (.worst (.affine 5 0) (.affine 0 60)) do throw (IO.userError "aligned maxima failed")
  -- n+n² ≤ 2n² needs a finite prefix and a shifted polynomial comparison.
  let square := V2.Stream.Formula.visits 1 (.affine 1 0)
  unless Replacement.formulaFits (.add (.affine 1 0) square) (.visits 2 (.affine 1 0)) do
    throw (IO.userError "polynomial comparison failed")
  let saturate := "fn sat(word x) returns word steps infer
    ensures result == select(x, x-1, 0) { return select(x,x-1,0); }"
  discard <| IO.ofExcept (against (← lib "fn sat(word n) returns word steps infer
    ensures result == select(n,n-1,0) { if n == 0 { return 0; } return n-1; }") (← lib saturate))
  reject saturate "fn sat(word x) returns word steps infer { return 0; }" "exact result"
  reject saturate "fn sat(word x) returns word steps infer
    ensures result == x - 1 { return x - 1; }" "exact result"
  let spec ← lib "fn f(word x, word d) returns word steps infer
    ensures result == x + d * 3 { let y = x; repeat 3 { set y = y + d; } return y; }"
  let compact ← lib "fn f(word n, word k) returns word steps infer
    ensures result == 3 * k + n { return n + 3 * k; }"
  discard <| IO.ofExcept (against compact spec)
  IO.println "replacement tests passed"
