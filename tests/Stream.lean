import V.Stream
import V.Project

open V
open Scalar (Word)
open Stream

private def readStream (source : String) (helpers : List Scalar.Helper := []) :
    Except String (Func × List String) := do
  let "stream" :: rest ← Scalar.lex source | throw "expected stream"
  Stream.parse helpers rest

private def exampleFile (name : String) : IO Func := do
  let (lib, tail) ← IO.ofExcept (← Modules.read s!"examples/{name}.v")
  let [f] := lib.streams | throw (IO.userError s!"expected one stream from {name}")
  unless tail.head? == some "pool" do throw (IO.userError "pool not preserved")
  return f

private def inlineStream (s : String) (helpers : List Scalar.Helper := []) : IO Func := do
  let (f, tail) ← IO.ofExcept (readStream s helpers)
  unless tail.isEmpty do throw (IO.userError "tokens left over")
  return f

private def checkPass (f : Func) (rs : Readers) (args : List Word)
    (expected : List Word) (result : Word) (width cost : Nat) : IO Unit := do
  let n := rs.foldl (fun best xs => max best xs.length) 0
  let (out, ret) := f.run rs args
  unless out == expected && ret == result do
    throw (IO.userError s!"{f.name} got {out}, returned {ret}")
  let actual := (f.pass rs args).2.steps.peak
  unless width == f.width n && out.length ≤ width && cost == f.cost n && actual ≤ cost do
    throw (IO.userError s!"{f.name} n={n} work={actual}/{f.cost n} {f.formula}, width={f.width n} {f.widthFormula}")

private def reject (s : String) : IO Unit := do
  if let .ok _ := readStream s then throw (IO.userError s!"accepted invalid program {s}")

def main : IO Unit := do
  let frame ← exampleFile "framing"
  unless frame.formula == "(10*n + 9)" && frame.widthFormula == "(2*n + 2)" do
    throw (IO.userError "unexpected framing formulas")
  checkPass frame [[42,0,7]] [] [42,0,0,7,0,1] 3 8 39
  checkPass frame [[]] [] [0,1] 0 2 9
  let merge ← exampleFile "merge"
  checkPass merge [[1,4],[2,4,7]] [] [1,2,4,4,7] 0 6 43
  checkPass merge [[1,3,4],[]] [] [1,3,4] 0 6 43
  checkPass merge [[],[0]] [] [0] 0 2 15
  let gather ← exampleFile "gather"
  checkPass gather [[42,11],[1,3,0]] [] [11,42] 1 3 29
  checkPass gather [[],[0,4294967295]] [] [] 2 2 21
  let zip ← inlineStream "stream dot(mut array d, array a, array b, word base) returns word steps infer {
    let sum = base;
    for x in a, y in b { emit d x * y; set sum = sum + x * y; }
    return sum;
  }"
  checkPass zip [[1,2,3],[2,4]] [10] [2,8] 20 3 41
  let nested ← inlineStream "stream cross(mut array d, array a, array b) returns word steps infer {
    for x in a {
      for y in b { if x != y { emit d x + y; } }
    }
    return len(a) * len(b);
  }"
  checkPass nested [[1,2],[1,3]] [] [4,3,5] 4 4 45
  let concat ← inlineStream "stream both(mut array d, array a, array b) steps infer {
    for x in a { emit d x; }
    for x in b { emit d x; }
  }"
  checkPass concat [[1,2],[3]] [] [1,2,3] 0 4 14
  let roll ← inlineStream "stream roll(mut array d, word x) steps infer { emit d x + 1; }"
  checkPass roll [] [4294967295] [0] 0 1 4
  let tokens ← IO.ofExcept <| Scalar.lex "mix(word x) returns word steps infer { return x ^ 7; }"
  let (helper, _) ← IO.ofExcept (Scalar.parseHelper [] tokens)
  let mapped ← inlineStream "stream map(mut array d, array a) steps infer {
    for x in a { emit d mix(x); }
  }" [helper]
  checkPass mapped [[7,0]] [] [0,7] 0 2 (1 + 2*(3 + helper.cost))
  let header := "stream bad(mut array d, array a) steps infer { "
  for body in [
    "for x in a { set x = 1; }",
    "for x in d { emit d x; }",
    "for x in a { emit a x; }",
    "for x in a { } emit d x;",
    "emit d len(d);",
    "if index x = 0 in a { } else { emit d x; }",
    "if 0 { emit d missing; }",
    "let x = 0; for x in a {}",
    "for x in a, y in a prefer x <= y as z { emit d x; }",
    "return 0;",
    "let x = 0; let x = 1;"
  ] do reject (header ++ body ++ " }")
  reject "stream bad(mut array d, array d) steps infer {}"
  reject "stream bad(mut array d) returns word steps infer {}"
  reject "stream bad(mut array d) returns word steps infer { return 0; emit d 1; }"
  let inputs : Readers := [[], [0], [1], [0,0], [0,2], [1,2], [2,2,4], [1,3,5,7]]
  for a in inputs do
    for b in inputs do
      let n := max a.length b.length
      let merged := (a ++ b).mergeSort (· ≤ ·)
      checkPass merge [a,b] [] merged 0 (2*n) (14*n + 1)
      let selected := b.filterMap (fun i => a[i.toNat]?)
      checkPass gather [a,b] [] selected (BitVec.ofNat 32 (b.length - selected.length)) n (8*n + 5)
  IO.println "stream tests passed"
