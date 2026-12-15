import V.CountedSemantics
import TestSuite.Support

namespace TestSuite.Parsing
open V

private def testReferences : IO Unit := do
  let (_, _, [fn], _, _) ← fromExcept (parseModule "
    own fn inspect(array) returns array {
      match {
        Left { first { call contract via(); } }
        Right { borrow second.read() into n; wrap Result.Ok; }
      }
    }")
    | throw (IO.userError "expected one owner")
  requireCheck "visibility keeps the namespace and order of nested references"
    (fn.body.flatMap OwnStmt.references ==
      [.owner .contract "via", .array "read", .typeName "Result"])
  requireCheck "call summaries omit constructors and resolve the loan boundary"
    (fn.body.flatMap (OwnStmt.calls {}) == [(.contract, "via"), (.linked, "read")] &&
     fn.body.flatMap (OwnStmt.calls {"read"}) == [(.contract, "via"), (.contract, "read")])

private def testIndexedCalls : IO Unit := do
  let (_, [fn]) ← fromExcept (parseLibrary "
    fn visit(mut array a, word x) steps infer {
      repeat 2 {
        if index i = x in a {
          repeat 1 { call hit(a, convert(x)) into x; next; }
        } else { call miss(a); }
        call after(a); next;
      }
      for end in reverse 1 .. len(a) { call prepare(a); call finish(a[0 .. end]); }
    }")
    | throw (IO.userError "expected one indexed wrapper")
  requireCheck "nested calls keep source order and a single shared continuation"
    (fn.calls == ["hit", "miss", "after", "prepare", "finish"])
  expectErrorContaining "resolve word arguments in nested calls" "unknown word function 'convert'"
    (WordEnv.bindArray {} fn)

private def testCountedSource : IO Unit := do
  let guide ← IO.FS.readFile "docs/Verification.md"
  let some text := (guide.splitOn "```v\n").drop 1 |>.find? (·.startsWith "fn prefixSum(")
    | throw (IO.userError "missing counted loop example in the verification guide")
  let code :: _ :: _ := text.splitOn "\n```"
    | throw (IO.userError "unterminated counted loop example")
  let (_, [fn]) ← fromExcept (parseLibrary code)
    | throw (IO.userError "expected one counted loop")
  requireCheck "the verification guide matches the prefix sum declaration"
    (reprStr { fn with source := {} } == reprStr Borrow.Indexed.Counted.PrefixSum.source)

def run : IO Unit := do
  testCountedSource
  testReferences
  testIndexedCalls
  expectError "missing semicolon" (parse "fn bad(n) steps infer { inc }")
  expectError "unbalanced expression" (parse "fn bad(n) steps exact (1 + n {}")
  expectError "trailing input" (parse "fn bad(n) steps infer {} unexpected")
  expectError "missing declaration" (parse "// no functions")
  expectErrorContaining "pool imports need a pool" "line 2: put 'use' inside the pool"
    (parseFile "// example\nuse \"codec.vlib\";")
  let late := "linear T { Hold(array); } use \"codec.vlib\";"
  for (kind, result) in [("library", (parseModule late).map fun _ => ()),
                         ("pool", (parsePool (poolSource 1 0 0 0 late)).map fun _ => ())] do
    expectErrorContaining s!"late import in {kind}" "place 'use' before local declarations" result
  expectErrorContaining "unterminated owner block" "to close the owned function block"
    (parseModule "own fn pass(array) returns array {")
  let [fn] ← fromExcept (parse "fn order(n) steps infer { inc; dec; repeat n {} }")
    | throw (IO.userError "expected one declaration")
  let .seq .inc (.seq .dec (.repeatN .skip)) := fn.body
    | throw (IO.userError "block parser changed order, association or empty block")

end TestSuite.Parsing
