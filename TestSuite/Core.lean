import TestSuite.Support

namespace TestSuite.Core
open V V.Borrow V.Borrow.Indexed

local instance : NeZero radix := ⟨by decide⟩

def run : IO Unit := do
  let src ← IO.FS.readFile "examples/word-core/score.vlib"
  let (_, _, _, [scan], words) ← fromExcept (parseModule src)
    | throw (IO.userError "expected one array scan")
  let env ← fromExcept (WordEnv.extend {} 0 words)
  let some (_, f) := env["score"]? | throw (IO.userError "missing score")
  let some (_, pair) := env["pairScore"]? | throw (IO.userError "missing pairScore")
  let .isTrue h := (inferInstance : Decidable (f.params.length = 1)) | throw (IO.userError "score arity")
  let .isTrue hp := (inferInstance : Decidable (pair.params.length = 2)) | throw (IO.userError "pairScore arity")
  for n in [0, 1, 9, 10, 41, 99, 1000000000, radix - 1] do
    let x ← fromExcept (wordLiteral n)
    let args := (#v[x]).cast h.symm
    let out := f.run args
    requireCheck "word loop agrees with the core interpreter"
      (f.interpret args == (out.val, out.spent))
    let both := (#v[x, x]).cast hp.symm
    let result := pair.run both
    requireCheck "two calls use the original arguments and pay twice"
      (pair.interpret both == (result.val, result.spent) &&
        result.val.val == 2 * out.val.val && result.spent == 2 * out.spent + 4)
  let linked ← fromExcept (env.bindArray scan)
  let [.indexed cursor _ 1 ops] := linked.body | throw (IO.userError "expected counted loop")
  let body ← fromExcept (compileCounted linked cursor 1 (by decide) ops)
  let s : State linked.params.length 3 :=
    ⟨#v[0, 41, 4294967295], Vector.replicate _ 0⟩
  let (expected, ticks) := Counted.execute body s
  let (actual, spent) := Block.scan body.action s
  requireCheck "variable-price indexed stores agree on data, frame and work"
    (actual.data == #v[0, 5, 15] && expected.data == actual.data &&
     expected.vars == actual.vars && ticks == spent && ticks < 3 + 3 * (body.action.cost + 2))

  let some (source, work) := ScanSource.eval linked 1 ops s
    | throw (IO.userError "linked source rejected a checked scan")
  requireCheck "source evaluation agrees without using the compiled instructions"
    (source.data == actual.data && source.vars == actual.vars && work == spent)

  let bundle ← Library.loadBundle "examples/exact-words/scan.vlib"
  let fs ← fromExcept (Borrow.link bundle.pool)
  let some client := fs.functions.find? (·.decl.name == "accumulate")
    | throw (IO.userError "expected scan client")
  let compact ← IO.FS.readFile "examples/exact-words/compact.vlib"
  let (_, _, _, _, helpers) ← fromExcept (parseModule compact)
  let words ← fromExcept (WordEnv.extend {} 0 helpers)
  let init ← fromExcept (prepareLocals client.decl)
  let scope := { client.decl with params := init.names }
  let proof ← fromExcept (Relink.checkClient words fs scope client.decl.body)
  let buf : Buffer := ⟨#[4, 0, 1, 4294967295, 3], 8, by decide⟩
  let vs := Vector.replicate client.decl.params.length (8 : Word)
  let before := (proof.before.init init.frame).run buf vs (by intro h; contradiction)
  let after := (proof.after.init init.frame).run buf vs (by intro h; contradiction)
  requireCheck "the relinked executable carries state through both scans and the return"
    (proof.count == 2 && before.after.data == #[14, 8, 8, 0, 17] &&
      before.after.data == after.after.data && before.after.capacity == after.after.capacity &&
      before.result.word? == some 17 && after.result.word? == some 17 &&
      before.peak.val == after.peak.val && after.work < before.work)

end TestSuite.Core
