import V

open V

namespace Workloads.Hints

private def parseTestPool (body : String) : Except String Pool :=
  (parsePool ("pool steps 60 cells 20 slots 0 frames 2 {" ++ body ++ "}")).map Prod.snd

private def fromCheck (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error msg => throw (IO.userError msg)

private def requireRejected (label source : String) : IO Unit := do
  let pool ← fromCheck (parseTestPool source)
  if (Borrow.link pool).isOk then
    throw (IO.userError s!"link accepted invalid proof clause: {label}")
  if (Pool.check [] pool).isOk then
    throw (IO.userError s!"pool checker accepted invalid proof clause: {label}")

private def identity (clauses : String) : String :=
  "own fn keep(array, word width) returns array " ++ clauses ++ " {} "

private def expectThreeFrames (p : Pool) : IO Unit := do
  let .error msg := Pool.check [] p
    | throw (IO.userError "accepted the deep fallback with only two frames")
  unless msg.contains "needs 3 frames" do throw (IO.userError msg)

private def admission : IO Unit := do
  let (_, .pool p) ← Library.load "examples/library/padding.v"
    | throw (IO.userError "expected padding pool")
  let report ← fromCheck (Pool.check [] p)
  unless report.contains "when count == 0 grant at_most 10 extra_cells at_most 0 frames 2" do
    throw (IO.userError "missing zero-count case")
  let general := { p with owners := p.owners.map fun f => { f with hints := [] } }
  let before ← fromCheck (Pool.trace [] general)
  let after ← fromCheck (Pool.trace [] p)
  unless before == after do throw (IO.userError "case split changed execution")
  let nonempty := { p with steps := 40, body := [
    .draw 40, .array "bytes", .bindOwner "bytes" "pad" "bytes" [.lit 1], .drop "bytes"] }
  expectThreeFrames nonempty
  let _ ← fromCheck (Pool.check [] { nonempty with frames := 3 })

/-- Both counts must be zero to eliminate growth. A refusal implies a
    positive count even when a previous operation changed the array. -/
private def combined : IO Unit := do
  let p ← fromCheck (parseTestPool "
    own fn tryOne(array, word n) returns array {
      reserve n; match { ready { cancel; } refused {} }
    }
    own fn both(array, word x, word y) returns array
    {
      call tryOne(x); call tryOne(y);
    }
    own fn empty(array) returns array
    prove { grant <= 10, extra_cells <= 0, frames <= 3; } { call both(0, 0); }
    draw 60; array a; let a = call both(a, 0, 0); drop a;")
  let table ← fromCheck (Borrow.link p)
  let _ ← fromCheck (Pool.check [] p)
  for (args, noGrowth) in [([0,0],true), ([0,1],false), ([1,0],false)] do
    let ⟨f, words⟩ ← fromCheck (Linear.resolve table.owners "both" args)
    let price := (f.forWords words).summary
    unless (price.peak.eval 1 words == 0) == noGrowth do
      throw (IO.userError s!"unexpected case selection at {args}")

/-- Doubling the call graph increases coefficients, never the number of
    copies of a monomial. Identify the two parameters at a later call. -/
private def quadratic : IO Unit := do
  let x : Linear.Form 2 := .operand (.param 0)
  let y : Linear.Form 2 := .operand (.param 1)
  let width := (x.add y).add (.const 3)
  let square : Linear.Time 2 := .poly 0 0 1
  let mut p := square.after width
  for _ in [:256] do
    p := p.add p
    unless p.terms.length == 6 do
      throw (IO.userError "repeated addition duplicated a quadratic term")
  let q := p.pass (#v[.param 0, .param 0] : Vector (Linear.Operand 1) 2)
  unless q.terms.length == 3 && q.eval 4 #v[⟨5, by decide⟩] == 2^256 * 17 * 17 do
    throw (IO.userError "substitution lost a cross term or counted it twice")
  let split := p.together p
  -- Only capacity is split. Each side sees all word arguments and the constant.
  unless split.eval 4 #v[⟨2, by decide⟩, ⟨3, by decide⟩] == 2^256 * (12*12 + 8*8) do
    throw (IO.userError "split capacity discounted a shared word argument")

def run : IO Unit := do
  quadratic
  admission
  combined
  for (label, clauses) in [
      ("empty proof block", "prove {}"),
      ("duplicate cap", "prove { grant <= 2, grant <= 3; }"),
      ("unconditional infer", "prove { infer; }"),
      ("infer mixed with caps", "prove { when width == 0 infer, frames <= 1; }")] do
    if (parseTestPool (identity clauses)).isOk then
      throw (IO.userError s!"parser accepted invalid proof clause: {label}")

  for (label, clauses) in [
      ("uncalled function exceeds grant cap", "prove { grant <= 0; }"),
      ("uncalled function exceeds frame cap", "prove { frames <= 0; }"),
      ("self comparison", "prove { when width == width infer; }"),
      ("unknown right operand", "prove { when width == missing infer; }"),
      ("unknown guard parameter", "prove { when missing == 0 infer; }"),
      ("guard outside the word range", "prove { when width == 4294967296 infer; }"),
      ("cubic grant cap", "prove { grant <= capacity * width * width + 1; }"),
      ("quadratic cell cap", "prove { extra_cells <= capacity * width + 1; }"),
      ("unknown resource cap variable", "prove { grant <= missing + 1; }"),
      ("duplicate clauses for the same guard",
        "prove { when width == 1 infer; when width == 1 grant <= 1; }")] do
    requireRejected label (identity clauses)

  requireRejected "duplicate symmetric case"
    "own fn both(array, word x, word y) returns array
     prove { when y == x infer; when x == y infer; } {}"
  requireRejected "an equality does not imply zero"
    "own fn get(array, word x, word y) returns reservation
     prove { when y == x extra_cells <= 0; } { reserve y; }"
  requireRejected "uncalled function exceeds cell cap"
    "own fn acquire(array, word width) returns reservation prove {
      when width == 1 extra_cells <= 0;
    } { reserve width; }"
  requireRejected "wrong grant cap for a guard value that no call supplies"
    (identity "prove { when width == 1 grant <= 0; }" ++
      "draw 60; array a; let a = call keep(a, 0); drop a;")
  requireRejected "capacity denotes both input capacity and a word parameter"
    "own fn keep(array, word capacity) returns array prove { grant <= capacity + 1; } {}"

  let pool ← fromCheck (parseTestPool
    (identity "prove { grant <= 20, extra_cells <= 10, frames <= 2; }"))
  let table ← fromCheck (Borrow.link pool)
  let _ ← fromCheck (Pool.check [] pool)
  let inferred := "keep(array, word width) returns array grant at_most 1 extra_cells at_most 0 frames 1"
  unless (String.intercalate "\n" table.summaries).contains inferred do
    throw (IO.userError "loose proof caps changed the inferred ownership summary")

end Workloads.Hints
