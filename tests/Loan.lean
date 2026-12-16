import V.Codec
import V.Loan
import V.Project

/-! Run from the project root with `lake env lean --run tests/Loan.lean`. -/

open V V.Scalar

namespace LoanTest

def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def functions (src : String) : IO (List Loan.Func) := do
  let mut tokens ← IO.ofExcept (lex src)
  let mut fs := []
  for _ in [:tokens.length+1] do
    match tokens with
    | [] | "pool" :: _ => return fs
    | "fn" :: rest =>
      let (f, next) ← IO.ofExcept (Loan.parse [] fs rest)
      tokens := next
      fs := f :: fs
    | t :: _ => throw (IO.userError s!"unexpected token {t}")
  throw (IO.userError "parser did not advance")

def exampleFns (base : String) : IO (List Loan.Func) := do
  let (lib, tail) ← IO.ofExcept (← Modules.read s!"examples/{base}.v")
  check (tail.head? == some "pool") "missing example pool"
  return lib.loans

def find (fs : List Loan.Func) (key : String) : IO Loan.Func := do
  let some f := fs.find? (·.name == key) | throw (IO.userError s!"missing '{key}'")
  return f

def verify (f : Loan.Func) (xs : List Word) (rs : List (List Word)) (args : List Word)
    (expected : List Word) (value : Word := 0) : IO Unit := do
  let n := Loan.limit xs rs
  let r := f.execute xs rs args
  let cost := Usage.tick (f.cost n)
  check ((f.body.compile xs.length n).quote Loan.price == cost) s!"bad quote for {f.name}"
  check (decide (r.2.Le cost)) s!"over budget in {f.name}"
  check ((r.1.data.toList, r.1.result) == (expected, value))
    s!"{f.name} on {xs} expected {expected} and {value}, got {r.1.data.toList} and {r.1.result}"

def words : Nat → List (List Word)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun xs => [0 :: xs, 1 :: xs, 4294967295 :: xs]

def codecAndSort : IO Unit := do
  let fs ← exampleFns "codec"
  let enc ← find fs "encode"
  let dec ← find fs "decode"
  let enc2 ← find fs "encodeTwice"
  let dec2 ← find fs "decodeTwice"
  let sort ← find (← exampleFns "selection-sort") "selectionSort"
  check (enc.formula == "9*n + 1" && dec.formula == "7*n + 1") "unexpected codec prices"
  verify sort [8,4294967295,2,8,0] [] [] [0,2,8,8,4294967295]
  for n in [:5] do
    check (enc2.cost n == 18*n + 6 && dec2.cost n == 14*n + 6) "bad inlining prices"
    for xs in words n do
      let b := Buffer.ofList xs
      let ds := (Codec.encode b 5).data
      let twice := (Codec.encode (Codec.encode b 0) 0).data
      verify enc xs [] [5] ds
      verify dec ds [] [5] xs
      verify enc2 xs [] [] twice
      verify dec2 twice [] [] xs
      verify sort xs [] [] (xs.mergeSort (· ≤ ·))

def distance : IO Unit := do
  let f ← find (← exampleFns "distance") "editDistance"
  let text : List Word := [9,1,2,4,8]
  let pattern : List Word := [1,2,3]
  verify f [99,99,99,99,77] [text,pattern] [0] [5,4,3,3,77] 3
  verify f [5,4,3,3,77] [text,pattern] [1] [0,1,2,2,77] 1
  verify f [0,1,2,2,77] [pattern,pattern] [0] [3,2,1,0,77] 0
  verify f [3,2,1,0,77] [pattern,text] [0] [3,2,1,0,77] 4294967295
  verify f [] [[],[]] [0] [] 4294967295
  verify f [42] [[],[]] [0] [0] 0
  verify f [42,42] [text,[8]] [1] [0,0] 0

def heap : IO Unit := do
  let fs ← exampleFns "heap"
  let largest ← find fs "largest"
  let smallest ← find fs "smallest"
  let path ← find fs "leaf_path_sum"
  let samples : List Word := [8,2,8,4,12,3,1,8]
  verify path samples [] [] samples 22
  verify path [] [] [] [] 0
  verify path [4294967295,1] [] [] [4294967295,1] 0
  let sorted := samples.mergeSort (· ≤ ·)
  for k in [:samples.length+1] do
    verify largest (List.replicate k 0) [samples] [] (sorted.reverse.take k)
    verify smallest (List.replicate k 4294967295) [samples] [] (sorted.take k)

def forest : IO Unit := do
  let fs ← exampleFns "forest"
  let init ← find fs "forest_init"
  let representative ← find fs "forest_find"
  let merge ← find fs "forest_union"
  let connected ← find fs "forest_connected"
  let tag : Word := 2147483648
  verify init (List.replicate 8 99) [] [] (List.replicate 8 tag)
  let mut tree := List.replicate 8 tag
  for (a,b) in [(0,1),(2,3),(4,5),(6,7),(0,2),(4,6)] do
    let (out, changed) := merge.run tree [] [a,b]
    check (changed == 1) "distinct components should merge"
    tree := out
  let joined : List Word := [tag+7,0,0,2,0,4,4,6]
  let compressed : List Word := [tag+7,0,0,2,0,4,0,0]
  verify connected tree [] [0,4] tree 0
  verify merge tree [] [0,4] joined 1
  verify representative joined [] [7] compressed 0
  verify connected compressed [] [0,7] compressed 1
  verify merge compressed [] [7,0] compressed 0
  verify merge compressed [] [3,8] compressed 0
  verify representative compressed [] [4294967295] compressed 4294967295
  verify representative [] [] [0] [] 4294967295

def traversals : IO Unit := do
  let fs ← functions "
    fn visit(mut array a, word take) {
      for item in reverse a limit take {
        set item = item + 9;
        set take = 0;
      }
    }
    fn sum(mut array a, array b) returns word {
      let total = 0;
      repeat 2 {
        for x in b limit 2 { set total = total + x; }
        repeat 0 { set total = 100; }
      }
      return total;
    }
    fn choose(mut array a, word key) returns word steps at_most 6 {
      if key { return 42; }
      return key + 9;
    }"
  let visit ← find fs "visit"
  verify visit [1,2,3,4] [] [2] [1,2,12,13]
  verify visit [1,2,3,4] [] [0] [1,2,3,4]
  verify visit [1,2,3,4] [] [4294967295] [10,11,12,13]
  verify visit [] [] [2] []
  verify (← find fs "sum") [] [[5,7,11,13]] [] [] 24
  let choose ← find fs "choose"
  check (choose.cost 0 == 6) "an exiting arm must not pay the continuation"
  verify choose [] [] [1] [] 42
  verify choose [] [] [0] [] 9

def ranges : IO Unit := do
  let fs ← functions "
    fn mirror(mut array a) {
      for i in 0 .. len(a) / 2 { swap a[i] a[len(a) - 1 - i]; }
    }
    fn triples(mut array a) {
      state temp { first = 0; last = 0; }
      for i in 0 .. len(a) / 3 {
        load a[3*i] into temp.first;
        load a[2 + i*3] into temp.last;
        store a[i+i+i+1] temp.first + temp.last;
      }
    }
    fn lower(mut array a, word needle) returns word steps at_most 4*bits(n) + 6 {
      let pos = 0;
      partition item in a while item < needle into pos;
      return pos;
    }
    fn upper(mut array a, array b, word needle) returns word {
      let pos = 0;
      partition item in b while needle >= item into pos;
      return pos;
    }"
  let lower ← find fs "lower"
  let upper ← find fs "upper"
  let mirror ← find fs "mirror"
  let triples ← find fs "triples"
  verify triples [2,7,3,1,2,4294967295,8,4] [] [] [2,5,3,1,0,4294967295,8,4]
  for n in [:18] do
    let data := (List.range n).map (fun i => BitVec.ofNat 32 (i / 2))
    verify mirror data [] [] data.reverse
    check (lower.cost n == 4 * Loan.bits n + 6) "partition price"
    for k in [:n+2] do
      let needle := BitVec.ofNat 32 k
      let lo := (data.takeWhile (· < needle)).length
      let hi := (data.takeWhile (· ≤ needle)).length
      verify lower data [] [needle] data (BitVec.ofNat 32 lo)
      verify upper [3,1] [data] [needle] [3,1] (BitVec.ofNat 32 hi)

def scope : IO Unit := do
  let fs ← functions "
    fn bump(mut array a, array src, word x) returns word {
      for y in src { set x = x + y; }
      for word in a { set word = word + x; return word; }
      return 0;
    }
    fn outer(mut array b, array ref, word x) returns word {
      let r = 0;
      if index end = 1 in b { call bump(b[0 .. end], ref, x) into r; }
      return r + x;
    }"
  verify (← find fs "outer") [1,2,3] [[1,2]] [7] [11,2,3] 18
  let aliases ← functions "
    fn copy(mut array a, array src) {
      if index i = 0 in src {
        if index j = 0 in a {
          let v = 0;
          load src[i] into v;
          store a[j] v;
        }
      }
    }"
  for body in [
    "let i = 0; store a[i] 1;",
    "if index i = 0 in a { set i = 1; }",
    "if index i = 0 in a {} store a[i] 1;",
    "if index i = 0 in a { load b[i] into x; }",
    "if index i = 0 in b { store b[i] 1; }",
    "for x in b { set x = 2; }",
    "for x in a { call copy(a,b); }",
    "call copy(a,a);",
    "call copy(b,a);",
    "call unknown(a);",
    "let n = 0; let n = 1;",
    "let z = doesNotExist;",
    "ascend i in a { next i; }",
    "descend i in a { if index j = 0 in a { next j; } }",
    "for i in 0 .. len(a) / 0 { store a[i] 2; }",
    "for i in 0 .. len(a) / 3 { store a[3*i+3] 2; }",
    "for i in 0 .. len(a) / 3 { store a[4*i] 2; }",
    "for i in 0 .. len(a) { store a[i*i] 2; }",
    "for i in 0 .. len(a) { store a[len(b)-1-i] 2; }",
    "for i in 0 .. len(b) { store a[len(a)-1-i] 2; }",
    "partition v in a while v < 3 into v;",
    "state t { x = 0; x = 1; }",
    "break;",
    "next;",
    "return 1;",
    "push a 5;"] do
    let ts ← IO.ofExcept (lex ("bad(mut array a, array b) { " ++ body ++ " }"))
    if let .ok _ := Loan.parse [] aliases ts then
      throw (IO.userError s!"accepted invalid kernel {body}")
  let noResult ← IO.ofExcept (lex "bad(mut array a) returns word { if len(a) { return 1; } }")
  if let .ok _ := Loan.parse [] [] noResult then throw (IO.userError "accepted missing return")

def contracts : IO Unit := do
  let codec ← IO.FS.readFile "lib/codec.vlib"
  let ts ← IO.ofExcept (lex (codec.replace "9*n + 1" "9*n"))
  let .error reason := Loan.parse [] [] (ts.dropWhile (· != "fn")).tail
    | throw (IO.userError "accepted 9*n on the codec at length zero")
  check (reason.contains "n=0") "missing diagnostic for the empty input"
  let enc ← find (← exampleFns "codec") "encode"
  let wider : Loan.Bound := .add (.mul .size .size) (.add (.mul (.lit 8) .size) (.lit 1))
  -- n² + 8n + 1 dominates 9n + 1 after shifting the comparison by one.
  check (!Loan.Compare.verify enc.body.bound wider 0 && Loan.fits enc wider) "shift check"
  check (Loan.fits enc enc.body.bound) "reflexivity"
  let f ← find (← exampleFns "distance") "editDistance"
  let (exactBound, _) ← IO.ofExcept (Loan.Elab.ceiling.run (← IO.ofExcept (lex "(29*n+46)*n+51")))
  check (Loan.fits f exactBound) "quadratic comparison"
  let idx ← functions "
    fn increment(mut array a, word x) steps at_most (5*n + 1) + n {
      for i in 0 .. len(a) {
        load a[i] into x;
        store a[i] x + 1;
      }
    }
    fn stopAtRoot(mut array a) steps at_most 2*bits(n) + 1 {
      descend i in a { break; }
    }"
  verify (← find idx "increment") [0,7,4294967295] [] [7] [1,8,0]
  let heapFns ← exampleFns "heap"
  let top ← find heapFns "smallest"
  let (budget, _) ← IO.ofExcept (Loan.Elab.ceiling.run (← IO.ofExcept (lex "66*n*bits(n) + 26*n + 3")))
  check (Loan.fits top budget) "mixed logarithmic polynomial"

end LoanTest

def main : IO Unit := do
  LoanTest.codecAndSort
  LoanTest.distance
  LoanTest.heap
  LoanTest.forest
  LoanTest.traversals
  LoanTest.ranges
  LoanTest.scope
  LoanTest.contracts
  IO.println "fixed-length loans passed"
