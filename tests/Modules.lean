import V.Public

open V.Modules
open System (FilePath)

private def load (path : FilePath) : IO Library := do
  let (lib, rest) ← IO.ofExcept (← read path)
  unless rest.isEmpty do throw (IO.userError "unexpected trailing tokens")
  return lib

private def reject (path : FilePath) (part : String) : IO Unit := do
  let .error msg ← read path | throw (IO.userError s!"expected failure containing '{part}'")
  unless msg.contains part do throw (IO.userError s!"expected '{part}' in '{msg}'")

private def fn (key body : String) : String :=
  "fn " ++ key ++ "(word x) returns word steps infer { return " ++ body ++ "; }\n"

private def useFile (key : String) : String := "use \"" ++ key ++ "\";\n"

private def fixture (dir : FilePath) : IO Unit := do
  IO.FS.createDir (dir / "sub")
  let write := fun (p src : String) => IO.FS.writeFile (dir / p) src
  write "base" (fn "twice" "x * 2")
  write "sub/a" (useFile "../base" ++ "export twice, up;\n" ++
    fn "private" "x + 1" ++ fn "up" "private(twice(x))")
  write "b" (useFile "./base" ++ "export twice, down;\n" ++
    fn "private" "x - 1" ++ fn "down" "private(twice(x))")
  let imports := useFile "sub/a" ++ useFile "b"
  write "root" (imports ++ fn "both" "up(x) + down(x)")
  let lib ← load (dir / "root")
  unless lib.names == ["twice", "up", "down", "both"] do
    throw (IO.userError s!"wrong export set {lib.names}")
  let some both := lib.words.find? (·.name == "both") | throw (IO.userError "missing both")
  unless both.eval [12] == 48 do throw (IO.userError "private helpers collided")
  write "bad" (imports ++ fn "bad" "private(x)")
  reject (dir / "bad") "unknown word function"
  write "bad" (useFile "base" ++ useFile "unrelated")
  write "unrelated" (fn "other" "twice(x)")
  reject (dir / "bad") "unknown word function"
  write "unrelated" (fn "twice" "x * 2")
  reject (dir / "bad") "ambiguous import"
  write "bad" ("export visible;" ++ fn "visible" "x" ++ fn "hidden" "y")
  reject (dir / "bad") "unknown word"
  write "bad" ("export missing;" ++ fn "exists" "x")
  reject (dir / "bad") "unknown export"
  write "bad" (useFile "base" ++ "export twice, twice;")
  reject (dir / "bad") "duplicate export"
  let hidden := fn "visible" "x" ++ "proc hidden(array a) { push a 42; }"
  write "bad" ("linear Hidden = array; export visible;" ++ hidden)
  reject (dir / "bad") "must precede declarations"
  write "bad" ("export Hidden; linear Hidden = array; export visible;" ++ hidden)
  reject (dir / "bad") "duplicate export list"
  write "private" ("export visible; linear Hidden = array;" ++ hidden)
  let some root := (← graph (dir / "private")).toOption | throw (IO.userError "missing module")
  let .ok publicView := elaborate root | throw (IO.userError "failed to resolve exports")
  unless publicView.lib.names == ["visible"] && publicView.procs.isEmpty &&
      publicView.types.entries.isEmpty do throw (IO.userError "leaked private declarations")
  write "bad" (useFile "base" ++ "linear Box = array; export visible;" ++
    fn "visible" "x" ++ "proc twice(array a) { push a 7; }")
  reject (dir / "bad") "must precede declarations"
  write "bad" (useFile "base" ++ "stream twice(mut array a) steps infer {}")
  reject (dir / "bad") "duplicate function"
  write "bad" (useFile "sub/a" ++ "fn up(mut array a) steps infer {}")
  reject (dir / "bad") "duplicate function"
  write "bad" "fn bounded(mut array a) steps at_most 0 { let y = 0; }"
  if (← read (dir / "bad")).isOk then throw (IO.userError "accepted underfunded kernel")
  write "bad" (useFile "./sub/../bad")
  reject (dir / "bad") "cycle"
  write "cycle1" (useFile "cycle2")
  write "cycle2" (useFile "cycle1")
  reject (dir / "cycle1") "cycle"
  write "bad" (useFile "missing")
  reject (dir / "bad") "missing"
  write "bad" (useFile "/absolute")
  reject (dir / "bad") "relative"
  write "program" (imports ++ "pool { }")
  let (_, tokens) ← IO.ofExcept (← read (dir / "program"))
  unless tokens == ["pool", "{", "}"] do throw (IO.userError "pool tokens lost")
  write "bad" (useFile "program")
  reject (dir / "bad") "contains a pool"
  write "program" (imports ++ "proc example() { } pool { }")
  let (_, procTail) ← IO.ofExcept (← read (dir / "program"))
  unless procTail.head? == some "pool" do throw (IO.userError "pool lost after procedure")
  reject (dir / "bad") "contains a pool"
  write "base" (fn "twice" "x * 3")
  let changed ← load (dir / "root")
  let some again := changed.words.find? (·.name == "both") | throw (IO.userError "missing both")
  unless again.eval [12] == 72 do throw (IO.userError "stale module cache")
  IO.FS.writeBinFile (dir / "bad") ⟨#[255,0,255]⟩
  reject (dir / "bad") "UTF-8"
  let full := String.ofList (List.replicate 65536 ' ')
  write "limit" full
  discard <| load (dir / "limit")
  write "limit" (full ++ " ")
  reject (dir / "limit") "65536"
  for i in [:33] do write s!"depth{i}" (useFile s!"depth{i+1}")
  reject (dir / "depth0") "nesting"
  let mut many := ""
  for i in [:64] do
    many := many ++ useFile s!"m{i}"
    write s!"m{i}" ""
  write "many" many
  reject (dir / "many") "source files"

private def checkPrice (path key : String) (n : Nat) (expected formula : String) : IO Unit := do
  let files ← IO.ofExcept (← graph path)
  let .ok project := elaborate files | throw (IO.userError "elaboration failed")
  let lib := project.lib
  let line ← IO.ofExcept (price lib key n)
  unless line == expected && (project.describe true).contains formula &&
      project.tail.head? == some "pool" do
    throw (IO.userError s!"incorrect price or missing pool in {path}, got {line}")
  if (price lib "missing" 0).isOk then throw (IO.userError "priced a missing name")

def main : IO Unit := do
  IO.FS.withTempDir fixture
  checkPrice "examples/words.v" "score" 100 "word score steps=130 result<=15" "word pairScore steps=264"
  checkPrice "examples/codec.v" "encode" 4 "loan encode n=4 steps=37" "loan encode steps=9*n + 1"
  checkPrice "examples/gather.v" "gather" 3 "stream gather n=3 pass_steps=29 width=3" "width=n"
  IO.println "module tests passed"
