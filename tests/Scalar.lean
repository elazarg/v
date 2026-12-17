import V.Scalar

open V.Scalar

-- Both kernel reduction of source proofs and compiled parsing go
-- through the same literal reader.
example : V.decimal? "0004294967295" = some 4294967295 := by decide +kernel
example : V.decimal? "12345678901234567890" = some 12345678901234567890 := by decide +kernel
example : V.decimal? "123456789012345678901" = none := by decide +kernel
example : word? "1_0" = none := by decide +kernel
example : (Parse.amount.run ["1_0"]).toOption = some (10, []) := by decide +kernel
example : word? "4294967295" = some 4294967295 := by decide +kernel
example : word? "4294967296" = none := by decide +kernel

private def readExpr (src : String) (names : List String := []) : Except String Expr := do
  let (e, []) ← parseExpr [] names (← lex src) | throw "extra tokens"
  return e

private def readHelper (src : String) (hs : List Helper := []) : Except String Helper := do
  let (h, []) ← parseHelper hs (← lex src) | throw "extra tokens"
  return h

private def reject {α : Type} (test : Except String α) (name : String) : IO Unit :=
  if test.isOk then throw (IO.userError s!"accepted {name}") else pure ()

private def checkExpr (s : String) (expected : Word) : IO Unit := do
  let e ← IO.ofExcept (readExpr s)
  let (v, work) := e.run (fun _ => 0)
  unless v == expected && work == e.cost do throw (IO.userError s!"{s} returned {v} at {work}")

def main : IO Unit := do
  for raw in ["", "0", "00", "042", "0x1", "1_0", "1 ", "+1", "-1", "١", "４",
              "_1", "1_", "0_0", "1__0", "0_2_4", "1_0_",
              "4294967295", "18446744073709551616"] do
    let strict := if raw.all Char.isDigit then raw.toNat? else none
    unless V.decimal? raw == strict && V.decimal? raw (separators := true) == raw.toNat? do
      throw (IO.userError s!"decimal literal mismatch for '{raw}'")
  let toks ← IO.ofExcept (lex "use \"sub/file.v\"; // comment\r\na_1<<2 <= 0x34")
  unless toks == ["use", "\"sub/file.v\"", ";", "a_1", "<<", "2", "<=", "0x34"] do
    throw (IO.userError "lexer mismatch")
  let (e, rest) ← IO.ofExcept (parseExpr [] ["len(a)", "r.x"] (← IO.ofExcept (lex "len(a) - r.x in b")))
  unless rest == ["in", "b"] && e.cost == 3 && e.eval (bind ["len(a)", "r.x"] [8, 3]) == 5 do
    throw (IO.userError "length or field expression mismatch")
  for (src, val) in [
    ("1 + 2 * 3", 7), ("1 - 2 - 3", 0xFFFFFFFC), ("-1 + 1", 0),
    ("0xFFFFFFFF + 2", 1), ("0xffffffff * 2", 0xfffffffe), ("0xFFFFFFFF > 1", 1),
    ("7 / 0", 0), ("7 % 0", 7), ("0xFFFFFFFF / 2", 0x7FFFFFFF),
    ("0x80000000 >> 31", 1), ("1 << 0xffffffff", 0), ("3 << 1 + 2", 24),
    ("1 | 8 ^ (15 & 9)", 1), ("~0", 0xffffffff),
    ("select(!0, min(7,8), max(10,11))", 7), ("select(0, 10, max(10,11))", 11)
  ] do checkExpr src val
  for bad in ["4294967296", "0x", "0x7G", "1x", "min(0)", "unbound", "len(a)",
    "1+2*", "3 < 4 <= 5", "f()", "(1+2", "\"unclosed"] do reject (readExpr bad) bad
  let src ← IO.FS.readFile "examples/words.v"
  let "fn" :: ts ← IO.ofExcept (lex src) | throw (IO.userError "missing score")
  let (score, "fn" :: tail) ← IO.ofExcept (parseHelper [] ts) | throw (IO.userError "missing pairScore")
  let (pair, "pool" :: _) ← IO.ofExcept (parseHelper [score] tail) | throw (IO.userError "missing pool")
  unless score.cost == 130 && score.upper == 15 && score.run [0] == (0,12)
      && score.run [123] == (6,48) && pair.cost == 264 && pair.upper == 30
      && pair.run [7,123] == (13,76) && pair.run [0xFFFFFFFF,0xFFFFFFFF] == (30,264) do
    throw (IO.userError "score price/result mismatch")
  let f ← IO.ofExcept (readHelper "f(word x) returns word steps at_most 10 {
    if x == 0 { return 0; }
    return x - 1;
  }")
  unless f.cost == 5 && f.run [0] == (0,3) && f.run [7] == (6,5) do
    throw (IO.userError "early return price mismatch")
  let g ← IO.ofExcept (readHelper "g() returns word steps infer {
    state r { count = 0; sum = r.count; }
    repeat 0 { set r.sum = 99; }
    repeat 4 {
      set r.count = r.count + 1;
      if r.count == 2 { next; }
      repeat 3 { set r.sum = r.sum + r.count; break; set r.sum = 1000; }
    }
    return r.sum;
  }")
  unless g.eval [] == 8 do throw (IO.userError "nested repeat mismatch")
  for bad in ["{ if x { return 1; } }", "{ set x = 0; return x; }",
    "{ let x = 1; return x; }", "{ return f(x); }", "{ break; return 0; }",
    "{ repeat 0 { set missing = 1; } return 0; }", "{ repeat x {} return 1; }",
    "{ repeat 1 { return 0; } return 1; }", "ensures result <= 2 { return 3; }",
    "ensures result <= 2 { if x { return 2; } else { return 4; } }"] do
    reject (readHelper ("f(word x) returns word steps infer " ++ bad)) bad
  reject (readHelper "f() returns word steps at_most 1 { return 0; }") "underfunded body"
  reject (readHelper "f() returns word steps infer { return score(); }" [score]) "wrong arity"
  let advance ← IO.ofExcept (readHelper "advance(word x, word d) returns word steps infer
    ensures result == x + d * 3 {
      let y = x;
      repeat 3 { set y = y + d; }
      return y;
    }")
  unless advance.result.isSome && advance.eval [0xffffffff,1] == 2 && advance.cost == 21 do
    throw (IO.userError "symbolic repeat or wrap mismatch")
  let next ← IO.ofExcept (readHelper "nextWord(word y, word k) returns word steps infer
    ensures result == y + k * 3 { return advance(y,k); }" [advance])
  unless next.eval [3,7] == 24 do throw (IO.userError "published formula substitution failed")
  let active ← IO.ofExcept (readHelper "active(word x) returns word steps infer
    ensures result <= 1 ensures result == (x != 0) { if x { return 1; } return 0; }")
  unless active.upper == 1 && active.cost == 4 && active.eval [0] == 0 && active.eval [3] == 1 do
    throw (IO.userError "guard result mismatch")
  for bad in [
    "ensures result == x { return x + 1; }",
    "ensures result == select(x, x-1, 0) { return x-1; }",
    "ensures result == x ensures result == x { return x; }",
    "ensures result == x ensures result <= 1 { return x; }",
    "ensures result == y { let y = 2; return y; }",
    "ensures result == x { if x { return x; } return 3; }",
    "ensures result == x { return score(x); }"
  ] do reject (readHelper ("exact(word x) returns word steps infer " ++ bad) [score]) bad
  IO.println "scalar tests passed"
