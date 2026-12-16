import TestSuite.Support

namespace TestSuite.Search
open V

private def testWordComparisons : IO Unit := do
  let (_, pool) ← preparePool (poolSource 0 0 0 0 "
    fn compareWords(mut array buf, word x, word y) returns word steps infer {
      return select(x + 1 < y * 2,
        select(x != y, (x >= y) + 10*(x <= y), 99),
        (x == y) + 2*(x > y));
    }
    fn eager(mut array buf) returns word steps infer { return select(2, 7, 1 + 2*3); }
  ")
  let table ← fromExcept (Borrow.link pool)
  for (x, y, expected) in [
      (0, 1, 10), (0, 0, 1), (2, 1, 2), (radix - 1, 1, 1), (radix - 1, radix - 1, 99)] do
    let ⟨f, args⟩ ← fromExcept (Borrow.resolve table "compareWords" [x, y])
    let out := f.code.run Buffer.empty args 0
    requireCheck s!"word comparisons use unsigned, wrapping operands for {x} and {y}"
      (out.result.word?.map Fin.val == some expected)
  let ⟨f, args⟩ ← fromExcept (Borrow.resolve table "eager" [])
  let out := f.code.run Buffer.empty args 0
  requireCheck "select treats a nonzero condition as true and charges both branches"
    (out.result.word?.map Fin.val == some 7 && out.work == 9 && f.code.bound.eval 0 == 9)
  expectError "word comparisons do not chain without parentheses"
    (parsePool (poolSource 0 0 0 0 "
      fn bad(mut array buf, word x) returns word steps infer { return x < 2 < 3; }"))

private def testPartitionSearch : IO Unit := do
  let (_, .pool pool) ← Library.load "examples/library/search.vlib"
    | throw (IO.userError "expected an array library for search")
  let table ← fromExcept (Borrow.link pool)
  let sizes := [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33]
  let cases := [0, 0, radix / 2 - 1, radix / 2, radix / 2, radix - 1] ::
    sizes.map fun n => (List.range n).map fun i =>
      if i < n / 4 then 0 else if i + 2 ≥ n then radix - 1 else i / 2 + 1
  for words in cases do
    let mut buf := Buffer.empty
    for value in words do
      let some word := Word.ofNat? value | throw (IO.userError "invalid search test word")
      buf := (buf.push word).after
    let n := words.length
    let width := ((List.range (n + 1)).filter (fun k => decide (2 ^ k ≤ n))).length
    let budget := 4 * max 1 width + 6
    for key in [0, 1, 2, n / 2 + 1, radix / 2, radix - 2, radix - 1] do
      let lower := (words.takeWhile (fun word => decide (word < key))).length
      let upper := (words.takeWhile (fun word => decide (word ≤ key))).length
      for (name, expected) in [("bisect_left", lower), ("bisect_right", upper)] do
        let ⟨f, args⟩ ← fromExcept (Borrow.resolve table name [key])
        let out := f.code.run buf args 0
        let label := s!"{name} at length {n} and key {key}"
        requireCheck s!"correct partition index for {label}"
          (out.result.word?.map Fin.val == some expected)
        requireCheck s!"read-only search preserves the owner and its storage for {label}"
          (out.after.data == buf.data && out.after.capacity == buf.capacity && out.scratch == 0)
        requireCheck s!"logarithmic work and zero nested frames for {label}"
          (f.code.bound.eval n == budget && out.work ≤ budget &&
            out.work + out.refund == budget && f.code.depth == 0 && out.peak.val == 0)
        if name == "bisect_left" && key == 0 && (n == 0 || 2 ^ (width - 1) == n) then
          requireCheck s!"empty and power-of-two searches meet the expected endpoint bill for {label}"
            (out.work == (if n == 0 then 6 else budget))

private def testPartitionValidation : IO Unit := do
  for (label, detail, body) in [
      ("search cannot reborrow during a loop", "cannot search while an array element is live",
        "for item in buf { partition x in buf while x < key into pos; }"),
      ("search item cannot shadow a word parameter", "search item 'key' shadows a parameter",
        "partition key in buf while key < 2 into pos;"),
      ("search destination must already exist", "unknown word 'missing'",
        "partition item in buf while item < key into missing;")
  ] do
    let src := "fn bad(mut array buf, word key) returns word steps infer { let pos = 0; " ++
      body ++ "return pos; }"
    let (entries, pool) ← preparePool (poolSource 0 0 0 0 src)
    expectErrorContaining label detail (Pool.check entries pool)
  expectError "partition syntax requires an explicit destination"
    (parsePool (poolSource 0 0 0 0 "
      fn bad(mut array buf, word key) steps infer { partition item in buf while item < key; }"))
  expectPoolError "declared search budget must cover logarithmic and fixed work"
    (poolSource 0 0 0 0 "
      fn bad(mut array buf, word key) returns word steps at_most 4*bits(n) + 5 {
        let pos = 0;
        partition item in buf while item < key into pos;
        return pos;
      }
    ")

private def testLogCostBounds : IO Unit := do
  let base ← fromExcept (parseCostExpr "bits(n)")
  let shifted ← fromExcept (parseCostExpr "bits(n + 1)")
  for n in [0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32] do
    requireCheck s!"shifted bit length is monotone at {n}"
      (base.eval n ≤ shifted.eval n && shifted.eval n == base.eval (n + 1))
  requireCheck "bit length includes a minimum of one and changes at a power of two"
    ([0, 1, 2, 3, 4, 7, 8].map base.eval == [1, 1, 2, 2, 3, 3, 4])
  let product ← fromExcept (parseCostExpr "bits(n + 1)*n*bits(n) + 2*bits(n + 1)")
  let mixed ← fromExcept (parseCostExpr "7 + 3*n + 2*bits(n + 1) + bits(n)*4")
  for price in [base, shifted, mixed, product] do
    for d in [0, 1, 3, 15, 31, 127] do
      for m in [0, 1, 2, 8, 32, 66] do
        let expected := ((List.range m).map fun j => price.eval (d+j)).sum
        requireCheck s!"visit sum for {price.pretty} at {d} over {m} lengths"
          (Borrow.Stream.fastVisits price true d m == expected)
  let reordered ← fromExcept (parseCostExpr "n*bits(n)*bits(n + 1) + bits(n + 1) + bits(n + 1)")
  requireCheck "mixed logarithmic products commute and collect their like factors"
    (product.le reordered && reordered.le product &&
      product.normalize.pretty == reordered.normalize.pretty)
  -- The two fast paths multiply a sparse sum by one factor product.
  -- Include equal shifts, interleaved offsets and repeated factors.
  let factors := [base, shifted, Cost.bits 2, Cost.bits 7]
  for x in factors do
    for y in factors do
      for z in factors do
        let pair := Cost.mul x y
        let sum := Cost.add z y
        let left := Cost.mul pair sum
        let right := Cost.mul sum (.mul y x)
        let expanded := Cost.add (.mul x (.mul z y)) (.mul y pair)
        let grouped := (Cost.add left right).groupRate 2
        for price in [left, right, grouped] do
          requireCheck s!"collect equal factors in {price.pretty}"
            (price.le expanded && expanded.le price && price.normalize.pretty == expanded.normalize.pretty)
  let lower ← fromExcept (parseCostExpr "n*bits(n) + bits(n + 1)")
  let upper ← fromExcept (parseCostExpr "n*n*bits(n) + bits(n + 1)")
  requireCheck "a shift proves a mixed logarithmic inequality beyond coefficient comparison"
    (!lower.le upper && (lower.verifyCut upper 1).isSome && (lower.proveBound upper).isSome)
  requireCheck "swapping the mixed inequality cannot certify a smaller bound"
    (upper.proveBound lower).isNone

def run : IO Unit := do
  testWordComparisons
  testPartitionSearch
  testPartitionValidation
  testLogCostBounds

end TestSuite.Search
