import V

open V

namespace Workloads.Ascent

local instance : NeZero radix := ⟨by decide⟩

private def checked (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error msg => throw (IO.userError msg)

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"ascent: {msg}")

private def buffer (values : List Nat) : Buffer :=
  let data := (values.map fun x => (⟨x % radix, Nat.mod_lt _ (by decide)⟩ : Word)).toArray
  ⟨data, data.size, Nat.le_refl _⟩

private def pathSum (table : Borrow.Table) (n : Nat) : IO Unit := do
  -- Label one-based position j with -j so that long paths exercise word wraparound.
  let b := buffer ((List.range n).map fun i => radix - (i + 1))
  let visits := if n == 0 then 0 else n.log2 + 1
  let expected := ((List.range visits).map fun k => radix - (n >>> k)).sum % radix
  let ⟨fn, args⟩ ← checked (Borrow.resolve table "leaf_path_sum" [])
  let out := fn.code.run b args 0
  ensure (!out.full && out.result.word?.map Fin.val == some expected && out.after.data == b.data &&
    out.after.capacity == n && out.scratch == 0) s!"leaf path sum for length {n}"
  ensure (out.work == 8 + 13 * visits && fn.code.bound.eval n == 8 + 13 * (n.log2 + 1))
    s!"leaf path charge for length {n}"

private def heap (data : Array Word) (isMax : Bool) (values : List Nat) : Bool := Id.run do
  for i in [1:data.size] do
    let parent := data[(i-1)/2]!.val
    let child := data[i]!.val
    if (if isMax then parent < child else child < parent) then return false
  return (data.toList.map Fin.val).mergeSort == values.mergeSort

private def repair (table : Borrow.Table) (isMax : Bool) (n : Nat) : IO Unit := do
  let order := if isMax then "max" else "min"
  let values := (List.range n).map fun i => if isMax then n - i else i + 1
  let full := buffer values
  let spare : Buffer := ⟨full.data, full.capacity + 1, Nat.le_succ_of_le full.fits⟩
  let capacity := max 1 (2 * n)
  let ⟨sift, args⟩ ← checked (Borrow.resolve table s!"sift_{order}_up" [])
  if n ≤ 1 then
    let out := sift.code.run full args 0
    ensure (out.after.data == full.data && out.work == (if n == 0 then 6 else 13))
      s!"empty or singleton {order} heap"
  let ⟨down, words⟩ ← checked (Borrow.resolve table (if isMax then "siftDown" else "sift_min_down") [])
  for x in [0, n / 2, radix - 1] do
    let label := s!"{order} heap of length {n} with {x}"
    let broken := if n == 0 then [] else x :: values.drop 1
    let fixed := down.code.run (buffer broken) words 0
    ensure (!fixed.full && fixed.after.capacity == n && fixed.scratch == 0 &&
      heap fixed.after.data isMax broken) s!"sift down on {label}"
    let more := values ++ [x]
    let up := sift.code.run (buffer more) args 0
    ensure (!up.full && up.after.capacity == n + 1 && up.scratch == 0 &&
      heap up.after.data isMax more && sift.code.bound.eval (n+1) == 6 + 21 * ((n+1).log2 + 1))
      s!"sift up on {label}"
    let ⟨fn, actual⟩ ← checked (Borrow.resolve table s!"append_{order}" [x])
    let refused := fn.code.run full actual (capacity - 1)
    ensure (refused.full && refused.work == 2 && refused.after.data == full.data &&
      refused.after.capacity == n && refused.scratch == 0) s!"refusal on {label}"
    let reused := fn.code.run spare actual 0
    let grown := fn.code.run full actual capacity
    ensure (!reused.full && reused.after.data == up.after.data && reused.after.capacity == n + 1 &&
      reused.scratch == 0 && reused.work == 2 + table.dispatch + up.work &&
      fn.code.spareBound.eval n == 2 + table.dispatch + sift.code.bound.eval (n+1))
      s!"append with spare slot on {label}"
    ensure (!grown.full && grown.after.data == up.after.data && grown.after.capacity == capacity &&
      grown.scratch == n && grown.work == reused.work + n) s!"append with growth on {label}"

private def trial (body : String) : String :=
  "pool steps 0 cells 0 slots 0 frames 0 { fn trial(mut array a, word x) steps infer { " ++
  body ++ " } }"

private def probe (expr : String) : String :=
  "ascend i in a { if index p = " ++ expr ++ " { next p; } else { break; } }"

private def syntaxTests : IO Unit := do
  let (_, ternary) ← checked (parsePool (trial (probe "(i - 1) / 3")))
  for mode in [false, true] do
    let table ← checked (Borrow.linkWith mode ternary)
    let ⟨fn, args⟩ ← checked (Borrow.resolve table "trial" [0])
    let out := fn.code.run (buffer [0, 1, 2, 3]) args 0
    ensure (out.work == 16) "ternary parent should reach the root in one advance"
  let invalid := ["i / 2", "(i-1)/0", "(i-1)/1", "(i-2)/2", "(x-1)/2", "2*i+1"].map probe
  for body in invalid ++ [
    "ascend i in a { next i; }",
    "ascend i in a { if index x = (i-1)/2 { next x; } else { break; } }",
    "ascend i in a { if index p = (i-1)/2 { break; } else { load a[p] into x; break; } }",
    "ascend i in a { load a[(i-1)/2] into x; break; }",
    "descend i in a { if index j = (i-1)/2 { next j; } else { break; } }",
    "for i in 0 .. len(a) { load a[i/2] into x; }"] do
    let (_, pool) ← checked (parsePool (trial body))
    for mode in [false, true] do
      ensure (!(Borrow.linkWith mode pool).isOk) s!"accepted {body}"
  ensure (!(parsePool (trial (probe "(i-1)/x"))).isOk) "accepted a word divisor"

def run : IO Unit := do
  syntaxTests
  let (_, .pool pool) ← Library.load "examples/library/heap.vlib"
    | throw (IO.userError "expected a heap library")
  for mode in [false, true] do
    let table ← checked (Borrow.linkWith mode pool)
    for n in [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129] do
      pathSum table n
      for isMax in [false, true] do repair table isMax n

end Workloads.Ascent
