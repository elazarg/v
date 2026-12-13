import V

open V V.Borrow

namespace Workloads.Heap

local instance : NeZero radix := ⟨by decide⟩

private def checked (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error msg => throw (IO.userError msg)

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"heap: {msg}")

private def buffer (values : List Nat) : Buffer :=
  let data := (values.map fun x => (⟨x % radix, Nat.mod_lt _ (by decide)⟩ : Word)).toArray
  ⟨data, data.size, Nat.le_refl _⟩

/-- Reconstruct the shape from the actual linker output. The equality
    supplies the hypothesis of the length-sensitive work theorem. -/
private def plan (f : StreamFn) :
    Except String (Σ v c : Cost, PLift (f.plan = Stream.selectionPlan v c)) := do
  match h : f.plan with
  | .guardEq 0 word 1 (.finish (.capped 2 0 v) 1 (some 0) c) =>
    if hz : word = 0 then
      return ⟨v, c, ⟨by subst word; exact h⟩⟩
    else throw "expected a zero guard"
  | _ => throw "missing a guarded, capped loop with a final pass"

private def select (table : Table) (name : String) (values : List Nat) (limit : Nat) :
    IO Unit := do
  let ⟨f, args⟩ ← checked (resolveStream table name "dst" ["values"] [limit])
  let ⟨visit, finish, _⟩ ← checked (plan f)
  let src := buffer values
  let n := values.length
  let r := min n limit
  let out := f.run Buffer.empty [src] args r
  let sorted := values.mergeSort
  let want := (if name == "nlargest" then sorted.reverse else sorted).take r
  let label := s!"{name} n={n} k={limit} dispatch={table.dispatch}"
  ensure (!out.result.isFull && out.after.capacity == r && out.scratch == 0 &&
    out.after.data.toList.map Fin.val == want) s!"incorrect result or storage on {label}"
  let quote := f.plan.atLengths 0 0 [n] args.toList
  let visits := ((List.range n).map fun j => visit.eval (min j r)).sum
  let expected := if limit == 0 then 2 else 3 + visits + finish.eval r
  ensure (quote == expected && out.work ≤ quote && f.depth == 2*table.dispatch)
    s!"wrong visit or finish grant on {label}"
  ensure (visit.eval r == 44 * (r.log2 + 1) + 15 + 2*table.dispatch &&
      finish.eval r == 3 + table.dispatch + r*(17 + table.dispatch + 33*(r.log2 + 1)))
    s!"unexpected cost of heap maintenance on {label}"
  if r > 0 then
    let low := f.run Buffer.empty [src] args (r-1)
    ensure (low.result.isFull && low.work == 3 && low.after.capacity == 0 &&
      low.scratch == 0 && low.after.data.isEmpty) s!"edited before refusal on {label}"

private def helpers := "
  fn incAll(mut array a) steps infer {
    for x in a { set x = x + 1; }
  }
  fn append(mut array a, word x) steps infer {
    try reserve a else return;
    push a x;
  }
  fn grow(mut array a) steps infer {
    let x = 0;
    try reserve a else return;
    push a x;
  }
  fn prefixes(mut array a) returns word steps infer {
    let saved = 0;
    let sum = 0;
    for end in reverse 1 .. len(a) {
      load a[end] into saved;
      set sum = sum + saved;
      call incAll(a[0 .. end]);
    }
    return sum;
  }
  fn collect(mut array dst, array src, word k) steps infer {
    if k == 0 { return; }
    for x in src { call append(dst, x); }
    call incAll(dst);
  }"

private def fixture (extra : String) : IO Pool := do
  let (_, pool) ← checked (parsePool ("pool steps 0 cells 0 slots 0 frames 0 { " ++
    helpers ++ extra ++ " }"))
  return pool

private def composition : IO Unit := do
  let pool ← fixture ""
  for mode in [false, true] do
    let table ← checked (linkWith mode pool)
    let ⟨fn, args⟩ ← checked (resolve table "prefixes" [])
    for n in [0, 1, 2, 3, 8, 16] do
      let start := buffer (List.replicate n 0)
      let out := fn.code.run start args 0
      let expected := (List.range n).reverse
      ensure (out.after.data.toList.map Fin.val == expected && out.after.capacity == n &&
        out.result.word?.map Fin.val == some (expected.drop 1).sum)
        s!"prefix helper touched frozen suffix or lost local state at {n}"
    let initial := buffer [8, 9]
    let ⟨batch, take⟩ ← checked (resolveStream table "collect" "dst" ["src"] [1])
    let ⟨skipFn, skip⟩ ← checked (resolveStream table "collect" "dst" ["src"] [0])
    let empty := batch.run initial [Buffer.empty] take 0
    let early := skipFn.run initial [Buffer.empty] skip 0
    let refused := batch.run initial [buffer [1]] take 2
    let ok := batch.run initial [buffer [1]] take 3
    ensure (empty.after.data == #[9, 10] && early.after.data == initial.data && early.work == 2 &&
      refused.result.isFull && refused.after.data == initial.data && refused.after.capacity == 2 &&
      ok.after.data == #[9, 10, 2] && ok.scratch == 2) "final pass on empty, skipped or refused batch"
  for invalid in [
    "fn bad(mut array a) steps infer { for i in reverse 1 .. len(a) { call grow(a[0 .. i]); } }",
    "fn bad(mut array a) steps infer { for i in reverse 1 .. len(a) { call prefixes(a[0 .. i]); } }",
    "fn bad(mut array a) steps infer { for i in reverse 1 .. len(a) { store a[i+1] 0; call incAll(a[0 .. i]); } }",
    "fn bad(mut array a, array b) steps infer { for x in b { call append(a,x); } call grow(a); }",
    "fn bad(mut array a, array b) steps infer { for x in b { call append(a,x); } call incAll(b); }",
    "fn bad(mut array a, array b) steps at_most 6*n + 2 { for x in b { call append(a,x); } call incAll(a); }"] do
    let bad ← fixture invalid
    ensure (!(link bad).isOk) s!"linked invalid prefix or final pass {invalid}"

def run : IO Unit := do
  composition
  let (_, .pool pool) ← Library.load "examples/library/heap.vlib"
    | throw (IO.userError "expected heap selectors")
  for mode in [false, true] do
    let table ← checked (linkWith mode pool)
    for n in [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 129] do
      let values := (List.range n).map fun i => if i % 7 == 0 then radix - 1 else (i * 19 + 1) % 23
      for k in [0, 1, 3, n, radix - 1] do
        for name in ["nsmallest", "nlargest"] do select table name values k

end Workloads.Heap
