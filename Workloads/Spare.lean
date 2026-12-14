import V

open V

namespace Workloads.Spare

local instance : NeZero radix := ⟨by decide⟩

private def checked (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error msg => throw (IO.userError msg)

private def ensure (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError s!"spare-slot pricing: {label}")

private def source := "
  pool steps 0 cells 0 slots 0 frames 0 {
    fn append(mut array a, word x) steps infer {
      try reserve a else return;
      push a x;
    }
    fn padded(mut array a, word x) steps at_most 10*n + 20 {
      try reserve a else return;
      push a x;
    }
    fn save(mut array a, word x) returns word steps infer {
      try reserve a else return;
      push a x;
      return x;
    }
    fn receive(mut array a, word x) steps infer {
      try call save(a, x) into x else return;
      return;
    }
    fn guarded(mut array a, word x) steps infer {
      let value = x;
      if value == 0 { return; }
      call receive(a, value);
    }
    fn collect(mut array dst, array src) steps infer {
      for item in src { call append(dst, item); }
    }
    fn collectPadded(mut array dst, array src) steps infer {
      for item in src { call padded(dst, item); }
    }
    fn collectGuarded(mut array dst, array src) steps infer {
      for item in src { call guarded(dst, item); }
    }
  }"

private def single (pool : Pool) (table : Borrow.Table) (inlineCalls : Bool) : IO Unit := do
  let full : Buffer := ⟨#[8, 9], 2, by decide⟩
  let spare : Buffer := ⟨#[8, 9], 3, by decide⟩
  for name in ["append", "padded"] do
    let price ← checked (ArrayPricing.infer pool name inlineCalls)
    let keepPadding := name == "padded" && !inlineCalls
    for (b, space, work) in [(spare, 0, 2), (full, 4, 4), (full, 0, 2)] do
      let body := if keepPadding then 40 else if b.capacity == 3 then 2 else 4
      let quote ← checked (price.quote 2 b.capacity [])
      let s := Store.empty.put "a" (.buffer b) (by decide)
      let t ← checked (Pool.quote [] s (.apply name "a" [] [.lit 1] .discard [] none) table space)
      ensure (quote == body && t.need == 1 + body && t.give == body - work)
        s!"{price.mode} {name} grant and refund at capacity {b.capacity} with {space} free cells"

def run : IO Unit := do
  let (_, pool) ← checked (parsePool source)
  let _ ← checked (Pool.check [] pool)
  let full : Buffer := ⟨#[8, 9], 2, by decide⟩
  let spare : Buffer := ⟨#[8, 9], 5, by decide⟩
  let src : Buffer := ⟨#[1, 0, 3], 3, by decide⟩
  for inlineCalls in [false, true] do
    let table ← checked (Borrow.linkWith inlineCalls pool)
    single pool table inlineCalls
    let ⟨helper, _⟩ ← checked (Borrow.resolve table "append" [1])
    ensure (helper.code.bound.eval 100 == 102 && helper.code.spareBound.eval 100 == 2)
      "only the ordinary append contract includes copying"
    let price ← checked (ArrayPricing.infer pool "collect" inlineCalls)
    -- Each visit pays for the loop, argument, reserve check and push, plus direct dispatch.
    let rate := if inlineCalls then 4 else 5
    let _ ← checked (ArrayPricing.certify price
      (some (.add (.mul (.lit (rate + 1)) .param) (.lit 2))) none)
    for count in [0, 1, 3, 64] do
      let quote ← checked (price.quote 2 (2 + count) [count])
      ensure (quote == 2 + rate * count) s!"{price.mode} quote for {count} visits"

    let ⟨fn, args⟩ ← checked (Borrow.resolveStream table "collect" "dst" ["src"] [])
    let reused := fn.run spare [src] args 0
    let copied := fn.run full [src] args 5
    let refused := fn.run full [src] args 4
    let quote ← checked (price.quote 2 2 [3])
    ensure (!reused.result.isFull && reused.after.data == #[8, 9, 1, 0, 3] &&
      reused.work == 2 + rate * 3 && reused.scratch == 0 && reused.after.capacity == 5)
      "existing capacity covers all visits with zero extra space"
    ensure (!copied.result.isFull && copied.after.data == reused.after.data &&
      copied.work == quote && quote == reused.work + 2 && copied.scratch == 2)
      "a single preallocation copies the two original words"
    ensure (refused.result.isFull && refused.after.data == full.data && refused.work == 2)
      "one cell short refuses before the first visit"

    let padded ← checked (ArrayPricing.infer pool "collectPadded" inlineCalls)
    let paddedQuote ← checked (padded.quote 2 5 [3])
    -- Direct visits see the public prices 40, 50 and 60, plus three ticks each.
    ensure (paddedQuote == (if inlineCalls then 14 else 161))
      "direct visits retain the helper contract and inline visits re-infer it"

    let nested ← checked (ArrayPricing.infer pool "collectGuarded" inlineCalls)
    let nestedQuote ← checked (nested.quote 2 5 [3])
    let ⟨guarded, words⟩ ← checked (Borrow.resolveStream table "collectGuarded" "dst" ["src"] [])
    let out := guarded.run spare [src] words 0
    let visit := if inlineCalls then 13 else 16
    let skipped := if inlineCalls then 6 else 7
    ensure (nestedQuote == 2 + 3 * visit && out.work == 2 + 2 * visit + skipped &&
      !out.result.isFull && out.after.data == #[8, 9, 1, 3] && out.scratch == 0)
      "a guard skips the forwarded word bind and refunds the unused work"

end Workloads.Spare
