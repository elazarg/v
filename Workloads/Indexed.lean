import V

open V

namespace Workloads.Indexed

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError s!"indexed loops: {message}")

private def checked (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error msg => throw (IO.userError msg)

private def bufferOf (values : List Nat) : IO Buffer := do
  let mut buffer := Buffer.empty
  for value in values do
    let some word := Word.ofNat? value | throw (IO.userError s!"invalid test word {value}")
    buffer := (buffer.push word).after
  return buffer

private def pairDeltas (decode : Bool) : List Nat → List Nat
  | first :: second :: rest =>
    let next := if decode then (second + first) % radix else (second + radix - first) % radix
    first :: next :: pairDeltas decode rest
  | tail => tail

private def verify (direct inline : Borrow.Table) (name : String) (values expected : List Nat)
    (work : Option Nat := none) : IO Unit := do
  let buffer ← bufferOf values
  let ⟨source, sourceArgs⟩ ← checked (Borrow.resolve direct name [])
  let ⟨target, targetArgs⟩ ← checked (Borrow.resolve inline name [])
  let left := source.code.run buffer sourceArgs 0
  let right := target.code.run buffer targetArgs 0
  let label := s!"{name} on {values}"
  ensure (!left.full && !right.full &&
    left.after.data.toList.map Fin.val == expected && right.after.data.toList.map Fin.val == expected)
    s!"wrong result from {label}"
  ensure (left.after.capacity == buffer.capacity && right.after.capacity == buffer.capacity &&
    left.scratch == 0 && right.scratch == 0)
    s!"storage changed during {label}"
  ensure (right.work ≤ left.work && right.peak.val ≤ left.peak.val) s!"inlining increased resources for {label}"
  if let some ticks := work then
    ensure (left.work == ticks && right.work == ticks) s!"wrong work charge for {label}"

private def source (bound statement : String) : String :=
  "pool steps 0 cells 0 slots 0 frames 0 { " ++
    "fn trial(mut array a) steps infer { let tmp = 0; for i in " ++ bound ++ " { " ++
    statement ++ " } } }"

private def verifyBounds : IO Unit := do
  -- Evaluate a checked address above the word limit without allocating a buffer.
  let last ← checked (Borrow.Indexed.compileAddress "i" "a" 2 (by decide)
    (.add (.mul (.var "i") (.lit 2)) (.lit 1)))
  let cursor : Fin (4294967298 / 2) := ⟨2147483648, by decide⟩
  ensure ((last.read (n := 4294967298) cursor).val == 4294967297)
    "address arithmetic wrapped at the word limit"
  let (_, defaultDivisor) ← checked (parsePool (source "0 .. len(a)" "store a[i] 0;"))
  let direct ← checked (Borrow.link defaultDivisor)
  let inline ← checked (Borrow.linkWith true defaultDivisor)
  verify direct inline "trial" [7, radix - 1, 4] [0, 0, 0] (some 20)
  for (bound, statement) in [
    ("0 .. len(a)", "load a[len(a)] into tmp;"),
    ("0 .. len(a)", "store a[i - 1] 0;"),
    ("0 .. len(a)", "store a[(i - 1) + 1] 0;"),
    ("0 .. len(a) / 2", "load a[2 * i + 2] into tmp;"),
    ("0 .. len(a)", "load a[j] into tmp;"),
    ("0 .. len(a)", "load other[i] into tmp;"),
    ("0 .. len(a)", "load a[len(other) - 1] into tmp;"),
    ("0 .. len(other)", "load a[i] into tmp;"),
    ("0 .. len(a)", "set missing = 0;"),
    ("0 .. len(a)", "store a[i] missing;"),
    ("0 .. len(a)", "load a[i] into missing;"),
    ("0 .. len(a) / 0", "load a[i] into tmp;"),
    ("0 .. len(a) / 2", "load a[i * i] into tmp;"),
    ("0 .. len(a)", "store a[i] i;")] do
    let (_, pool) ← checked (parsePool (source bound statement))
    for inlineCalls in [false, true] do
      if let .ok _ := Borrow.linkWith inlineCalls pool then
        throw (IO.userError s!"indexed loops: accepted {bound} with {statement}")
  for bound in ["1 .. len(a)", "0 .. len(a) / i"] do
    if let .ok _ := parsePool (source bound "load a[i] into tmp;") then
      throw (IO.userError s!"indexed loops: accepted range {bound}")
  let (_, stale) ← checked (parsePool "
    pool steps 0 cells 0 slots 0 frames 0 {
      fn stale(mut array a) steps infer {
        for i in 0 .. len(a) { store a[i] 0; }
        for j in 0 .. len(a) { store a[i] 1; }
      }
    }")
  ensure (!(Borrow.link stale).isOk) "a cursor escaped its loop"

private def verifyReservation : IO Unit := do
  let (_, pool) ← checked (parsePool "
    pool steps 0 cells 0 slots 0 frames 0 {
      fn flipAppend(mut array a, word x) steps infer {
        try reserve a else return;
        for i in 0 .. len(a) / 2 { swap a[i] a[len(a) - 1 - i]; }
        push a x;
      }
    }")
  let full ← bufferOf [1, 2]
  let spare : Buffer := ⟨full.data, full.capacity + 1, Nat.le_succ_of_le full.fits⟩
  for inlineCalls in [false, true] do
    let table ← checked (Borrow.linkWith inlineCalls pool)
    let ⟨fn, args⟩ ← checked (Borrow.resolve table "flipAppend" [9])
    let refused := fn.code.run full args 3
    ensure (refused.full && refused.after.data == full.data &&
      refused.after.capacity == full.capacity && refused.scratch == 0 && refused.work == 2)
      "reserve refusal must precede the first swap"
    for (b, space, work) in [(full, 4, 19), (spare, 0, 17)] do
      let out := fn.code.run b args space
      ensure (!out.full && out.after.data.toList.map Fin.val == [2, 1, 9] && out.work == work)
        "the indexed pass must preserve the reserved slot for push"

def run : IO Unit := do
  let (_, .pool pool) ← Library.load "examples/library/indexed.vlib"
    | throw (IO.userError "expected indexed example library")
  let direct ← checked (Borrow.link pool)
  let inline ← checked (Borrow.linkWith true pool)
  let edge := [0, 1, radix / 2, radix - 2, radix - 1]
  let mut cases := (List.range 33).map fun n =>
    (List.range n).map fun i => (i * 2654435761 + n) % radix
  for first in edge do
    for second in edge do
      cases := [first, second] :: [first, second, radix - 1] :: cases
  for values in cases do
    let pairs := values.length / 2
    let encoded := pairDeltas false values
    verify direct inline "reverseCapture" values values.reverse (some (3 + 12 * pairs))
    verify direct inline "encodePairDeltas" values encoded (some (7 + 23 * pairs))
    verify direct inline "decodePairDeltas" encoded values (some (7 + 23 * pairs))
    verify direct inline "newestFirstDeltas" values (pairDeltas false values.reverse)
  verifyBounds
  verifyReservation

end Workloads.Indexed
