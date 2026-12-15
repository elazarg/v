import V

open V V.Borrow V.Borrow.Batch

namespace Workloads.Bounded
local instance : NeZero radix := ⟨by decide⟩

private def overwriteFirst : Tail 1 false false where
  bound := .lit 4
  run b args _ :=
    if nonempty : 0 < b.data.size then
      let after := b.write 0 args[0] nonempty
      ⟨.done, after, 3, by change 3 ≤ 4; decide, rfl, by simp [after, Buffer.write], 0⟩
    else
      ⟨.done, b, 1, by change 1 ≤ 4; decide, rfl, by simp, 0⟩

private def kernel : Kernel :=
  Kernel.capped 3 (Tail.push (fun xs => .full xs[0] 1) (.exit Exit.bare)) overwriteFirst 2 3 (fun x => .full #v[x] 3)

private def ensure (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError s!"bounded traversal: {label}")

private def checked (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error msg => throw (IO.userError msg)

private def sourcePool (contract before limit below full : String) : IO Pool :=
  checked ((parsePool ("
    pool steps 10000 cells 7 slots 0 frames 3 {
      fn appendOne(mut array a, word value) steps infer {
        try reserve a else return;
        push a value;
      }
      fn forwardAppend(mut array a, word value) steps infer { call appendOne(a, value); }
      fn overwrite(mut array a, word value, word weight) steps infer {
        for first in a { set first = value * weight; return; }
      }
      fn overwriteAll(mut array a, word value, word weight) steps infer {
        for item in a { set item = value * weight; }
      }
      fn collect(mut array dst, array src, word k, word len) " ++ contract ++ " {
        " ++ before ++ "
        if len == 0 { return; }
        for item in src {
          if len(dst) < " ++ limit ++ " { " ++ below ++ " } else { " ++ full ++ " }
        }
      }
      draw 10000;
      array src;
      push src 2;
      push src 3;
      array dst;
      call collect(dst, src, 1, 0);
      call collect(dst, src, 1, 2);
      drop dst;
      drop src;
    }")).map Prod.snd)

private def sourceTests : IO Unit := do
  let append := "call appendOne(dst, item);"
  let overwrite := "call overwrite(dst, item, len);"
  let inferred ← sourcePool "steps infer" "" "k" append overwrite
  let _ ← checked (Pool.check [] inferred)
  let trace ← checked (Pool.trace [] inferred)
  ensure (trace.any (·.contains "spent=2 returned=0 length=0 capacity=0 words=[]"))
    "a word parameter named len still works in an ordinary zero guard"
  ensure (trace.any (·.contains "length=1 capacity=1 words=[6]"))
    "a late visit uses the differently shaped full call"

  let forwarded ← sourcePool "steps infer" "" "k" "call forwardAppend(dst, item);" overwrite
  let _ ← checked (Pool.check [] forwarded)

  let scanning ← sourcePool "steps infer" "" "k" append "call overwriteAll(dst, item, len);"
  for inlineCalls in [false, true] do
    let price ← checked (ArrayPricing.infer inferred "collect" inlineCalls)
    let capped ← checked (price.quote 0 0 [20] (some [1, 2]))
    let unbounded ← checked (price.quote 0 0 [20])
    ensure (capped == unbounded) "both prepared append and early overwrite have a constant price"
    let scanPrice ← checked (ArrayPricing.infer scanning "collect" inlineCalls)
    let scanCap ← checked (scanPrice.quote 0 0 [20] (some [1, 2]))
    let scanAny ← checked (scanPrice.quote 0 0 [20])
    ensure (scanCap < scanAny) "a full scan pays for visits at capped lengths"
    let copy ← checked (price.quote 2 2 [20] (some [3, 2]))
    let spare ← checked (price.quote 2 3 [20] (some [3, 2]))
    let ample ← checked (price.quote 2 22 [20] (some [3, 2]))
    ensure (copy == spare + 2 && spare == ample) "copy exactly the existing prefix"

  let fixed ← sourcePool "steps infer" "" "k" overwrite overwrite
  let fixed ← checked (Pool.check [] { fixed with cells := 4 })
  ensure (fixed.contains "append at_most 0 reserve") "fixed arms preserve a full allocation"

  let padded ← sourcePool "steps at_most 100*n*n + 100*n + 100" "" "k" append overwrite
  let _ ← checked (Pool.check [] padded)
  let direct ← checked (Borrow.link padded)
  let inlined ← checked (Borrow.linkWith true padded)
  for table in [direct, inlined] do
    let summary := String.intercalate "\n" table.summaries
    ensure (summary.contains "append at_most min(len(src), max(0, k - len(dst)))")
      "an explicit step contract preserves the capped append summary"
  let explicitPrice ← checked (ArrayPricing.infer padded "collect" false)
  let explicitQuote ← checked (explicitPrice.quote 0 0 [2] (some [1, 2]))
  ensure (explicitQuote == 700) "direct mode reserves the explicit step contract"

  for (label, before, limit, below, full) in [
      ("wrong below destination", "", "k", "call appendOne(src, item);", overwrite),
      ("wrong full destination", "", "k", append, "call overwrite(src, item, len);"),
      ("loop item as limit", "", "item", append, overwrite),
      ("local as limit", "let localLimit = k;", "localLimit", append, overwrite),
      ("unknown below callee", "", "k", "call missing(dst, item);", overwrite),
      ("unknown full callee", "", "k", append, "call missing(dst, item);"),
      ("growing full branch", "", "k", append, append),
      ("forwarded growing full branch", "", "k", append, "call forwardAppend(dst, item);")] do
    let pool ← sourcePool "steps infer" before limit below full
    ensure (!(Borrow.link pool).isOk) s!"direct linker rejects {label}"
    ensure (!(Borrow.linkWith true pool).isOk) s!"inline linker rejects {label}"
    ensure (!(Pool.check [] pool).isOk) s!"pool checker rejects {label}"

def run : IO Unit := do
  sourceTests
  let words : List Word := [1, 2, 3, 4, 5]
  for n in [0:words.length + 1] do
    let count := min 3 n
    let out := kernel.execute Buffer.empty (words.take n) count
    ensure (!out.result.isFull && out.after.data.size == count &&
      out.after.capacity == count && out.scratch == 0) s!"fresh destination with {n} visits"
  let late := kernel.execute Buffer.empty words 3
  ensure (late.after.data == #[5, 2, 3] && late.work == 49 && late.peak.val == 2)
    "visits after saturation edit the first word and pay for actual work"

  let starting : Buffer := ⟨#[8, 9], 2, by decide⟩
  let copied := kernel.execute starting words 3
  ensure (!copied.result.isFull && copied.after.data == #[5, 9, 1] &&
    copied.after.capacity == 3 && copied.scratch == 2 && copied.work == 53)
    "one additional slot and two overlapping old slots fit exactly"
  let refused := kernel.execute starting words 2
  ensure (refused.result.isFull && refused.after.data == starting.data &&
    refused.after.capacity == starting.capacity && refused.scratch == 0 && refused.work == 2)
    "one less unit of space returns the original owner before any visits"

  let overfull : Buffer := ⟨#[8, 9, 10, 11], 6, by decide⟩
  let fixed := kernel.execute overfull words 0
  ensure (!fixed.result.isFull && fixed.after.data == #[5, 9, 10, 11] &&
    fixed.after.capacity == 6 && fixed.scratch == 0 && fixed.work == 52)
    "an initially overfull destination always takes the fixed-size branch"

end Workloads.Bounded
