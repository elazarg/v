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

end TestSuite.Core
