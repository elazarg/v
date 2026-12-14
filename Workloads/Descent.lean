import V

open V

namespace Workloads.Descent
local instance : NeZero radix := ⟨by decide⟩

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"descent: {msg}")

private def checked (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error msg => throw (IO.userError msg)

private def buffer (values : List Nat) : Buffer :=
  let data := (values.map fun x => (⟨x % radix, Nat.mod_lt _ (by decide)⟩ : Word)).toArray
  ⟨data, data.size, Nat.le_refl _⟩

/-- Verify the heap relation independently of the path a sift chooses. -/
private def ordered (a : Array Word) (firstChild : Nat) : Bool := Id.run do
  for i in [firstChild:a.size] do
    if a[(i-1)/2]!.val < a[i]!.val then return false
  return true

private def sift (table : Borrow.Table) (values : List Nat) : IO Unit := do
  let b := buffer values
  if !ordered b.data 3 then return
  let ⟨fn, args⟩ ← checked (Borrow.resolve table "siftDown" [])
  let out := fn.code.run b args 0
  let data := out.after.data
  ensure (!out.full && out.after.capacity == b.capacity && out.scratch == 0 &&
    ordered data 1 && (data.toList.map Fin.val).mergeSort == values.mergeSort)
    s!"sift changed the multiset or failed to restore order for {values}"
  ensure (fn.code.bound.eval values.length == 8 + 33 * (values.length.log2 + 1))
    "unexpected sift ceiling"
  if values.length ≤ 1 then
    ensure (out.work == if values.isEmpty then 8 else 15) "wrong empty or singleton charge"

private def smallHeaps (table : Borrow.Table) (values : List Nat) : Nat → IO Unit
  | 0 => sift table values
  | left+1 => do
    sift table values
    for x in [0, 1, radix - 1] do smallHeaps table (x :: values) left

private def inorder (n i : Nat) : Nat → List Nat
  | 0 => []
  | h+1 =>
    if i < n then inorder n (2*i+1) h ++ [i] ++ inorder n (2*i+2) h else []

private def search (table : Borrow.Table) (n : Nat) : IO Unit := do
  -- Label an arbitrary complete tree in order, leaving holes between keys.
  let mut tree := Array.replicate n 0
  for (i, rank) in (inorder n 0 (n.log2+1)).zipIdx do
    tree := tree.set! i (2 * rank + 1)
  let b := buffer tree.toList
  for key in (radix - 1) :: List.range (2*n+2) do
    let ⟨fn, args⟩ ← checked (Borrow.resolve table "treeContains" [key])
    let out := fn.code.run b args 0
    let expected := (tree.contains key).toNat
    ensure (!out.full && out.after.data == b.data && out.after.capacity == b.capacity &&
      out.result.word?.map Fin.val == some expected && out.scratch == 0)
      s!"membership for {key} in a {n}-node tree"
    ensure (fn.code.bound.eval n == 8 + 17 * (n.log2+1)) "unexpected lookup ceiling"
    if n == 0 || some key == tree[0]? then
      ensure (out.work == if n == 0 then 8 else 17) "the empty case or root hit paid for a child"

private def trial (body : String) : String :=
  "pool steps 0 cells 0 slots 0 frames 0 { fn trial(mut array a, word x) steps infer { " ++
  "descend i in a { " ++ body ++ " } } }"

private def reject : IO Unit := do
  for body in [
    -- A nested arm may rejoin. Only the complete visit needs a decision.
    "", "if x { break; }", "if x { next missing; } break;",
    "next i;",
    "if index j = 2*i { next j; } else { break; }",
    "if index j = i+1 { next j; } else { break; }",
    "if index j = 2*i-1 { next j; } else { break; }",
    "if index i = 2*i+1 { next i; } else { break; }",
    "if index x = 2*i+1 { next x; } else { break; }",
    "if index j = 2*i+1 { break; } else { load a[j] into x; break; }",
    "if x == 0 { break; } else { next missing; }",
    "if index j = 2*i+1 { store a[j] j; break; } else { break; }",
    "load a[2*i+1] into x; break;",
    "swap a[i] b[i]; break;"] do
    let (_, pool) ← checked (parsePool (trial body))
    for mode in [false, true] do
      ensure (!(Borrow.linkWith mode pool).isOk) s!"accepted {body}"
  for body in ["break; next i;", "push a x; break;"] do
    ensure (!(parsePool (trial body)).isOk) s!"parsed malformed descent {body}"

def run : IO Unit := do
  let (_, .pool pool) ← Library.load "examples/library/descent.vlib"
    | throw (IO.userError "expected a library")
  for mode in [false, true] do
    let table ← checked (Borrow.linkWith mode pool)
    smallHeaps table [] 7
    for n in [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129] do
      sift table ((List.range n).map fun i => if i == 0 then 0 else n - i)
      search table n
  reject

end Workloads.Descent
