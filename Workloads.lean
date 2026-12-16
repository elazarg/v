import V
import V.PipeRecovery
import Lean.Elab.Term

open V System
namespace Workloads

-- Derive the coverage checklist from the actual grammar. A new constructor
-- must appear in a working example before this suite will pass.
open Lean in
elab "variants% " ty:ident : term => do
  let .inductInfo info ← getConstInfo ty.getId | throwError "expected inductive"
  return toExpr (info.ctors.map Name.toString)

private def required : List String :=
  variants% V.Contract ++ variants% V.Cost ++ variants% V.Cmd ++ variants% V.Op ++
  variants% V.Delivery ++
  variants% V.Stmt ++ variants% V.Count ++ variants% V.Expr ++ variants% V.Cmp ++
  variants% V.Bin ++ variants% V.Driver ++ variants% V.ArrayStmt ++
  variants% V.IndexExpr ++ variants% V.IndexStmt ++ variants% V.PathStmt ++ variants% V.RepeatBound ++
  variants% V.MeasureSource ++ ["reserved measure", "spare measure"] ++
  variants% V.OwnShape ++ variants% V.OwnStmt ++ variants% V.OwnArg ++ variants% V.TrimEnd ++
  ["contract call", "progress promise", "net debit cap", "growth cap", "limited element scan", "reverse element scan", "focused word loan", "opaque linear type", "public exits", "live owner argument", "fixed array loan", "growing array loan", "stream loan", "contract loan", "commit loan", "first owner", "second owner", "match first", "match second", "nested owner", "owner split", "owner caps", "conditional owner caps", "owner parameter equality", "frames", "spent", "array steps infer", "array steps at_most", "pool call fallback", "library import",
    "returns word", "guard returns word", "call into word", "call then push", "fallible word delivery",
    "array local let", "array state member", "read-only array parameter", "guarded emit", "unconditional emit",
    "emit outside scan", "batch helper call", "stream entry guard", "capped contract", "named visit"]

private def cost (c : Cost) : List String :=
  (variants% V.Cost)[c.ctorIdx]! :: match c with
    | .lit _ | .param | .bits _ => []
    | .add x y | .mul x y => cost x ++ cost y

private def cmd (c : Cmd) : List String :=
  (variants% V.Cmd)[c.ctorIdx]! :: match c with
    | .inc | .dec | .call _ | .skip => []
    | .repeatN x => cmd x
    | .seq x y | .ifZero x y => cmd x ++ cmd y

private def decl (d : Decl) : List String :=
  let bounds := match d.contract with
    | .infer => []
    | .exact c | .atMost c => cost c
    | .exactCases x y | .atMostCases x y => cost x ++ cost y
  (variants% V.Contract)[d.contract.ctorIdx]! :: bounds ++ cmd d.body ++
    (if d.frames.isSome then ["frames"] else []) ++ (if d.spent.isSome then ["spent"] else [])

private def expr (e : Expr) : List String :=
  (variants% V.Expr)[e.ctorIdx]! :: match e with
    | .lit _ | .var _ => []
    | .bin op x y => (variants% V.Bin)[op.ctorIdx]! :: expr x ++ expr y
    | .compare op x y => (variants% V.Cmp)[op.ctorIdx]! :: expr x ++ expr y
    | .select condition yes no => expr condition ++ expr yes ++ expr no
    | .length _ => []
    | .min l r => expr l ++ expr r
    | .invoke _ args _ => args.flatMap expr

private def count (n : Count) : List String :=
  (variants% V.Count)[n.ctorIdx]! :: match n with
    | .lit _ => []
    | .capped x _ => expr x

private def stmt (s : Stmt) : List String :=
  (variants% V.Stmt)[s.ctorIdx]! :: match s with
    | .skip | .stop | .say _ => []
    | .seq a b => stmt a ++ stmt b
    | .showNum _ x | .set _ x => expr x
    | .times n body => count n ++ stmt body
    | .call _ n x _ => count n ++ expr x
    | .branch op x y a b =>
      (variants% V.Cmp)[op.ctorIdx]! :: expr x ++ expr y ++ stmt a ++ stmt b

private def indexExpr (e : IndexExpr) : List String :=
  (variants% V.IndexExpr)[e.ctorIdx]! :: match e with
    | .lit _ | .var _ | .length _ => []
    | .div a _ => indexExpr a
    | .add a b | .sub a b | .mul a b => indexExpr a ++ indexExpr b

private def indexStmt (s : IndexStmt) : List String :=
  (variants% V.IndexStmt)[s.ctorIdx]! :: match s with
    | .load _ index _ => indexExpr index
    | .store _ index value => indexExpr index ++ expr value
    | .swap _ i _ j => indexExpr i ++ indexExpr j
    | .call _ _ args dest =>
      (if dest.isSome then ["call into word"] else []) ++ args.flatMap expr
    | .set _ value => expr value

private def pathStmt (probe : P → List String) (s : PathStmt P N) : List String :=
  (variants% V.PathStmt)[s.ctorIdx]! :: match s with
    | .step op rest => indexStmt op ++ pathStmt probe rest
    | .branch test yes no rest => expr test ++ pathStmt probe yes ++ pathStmt probe no ++ pathStmt probe rest
    | .probe _ index yes no rest => probe index ++ pathStmt probe yes ++ pathStmt probe no ++ pathStmt probe rest
    | .nested limit body rest =>
      (variants% V.RepeatBound)[limit.ctorIdx]! :: pathStmt probe body ++ pathStmt probe rest
    | .done | .next _ | .stop => []

private partial def arrayStmt (s : ArrayStmt) : List String :=
  (variants% V.ArrayStmt)[s.ctorIdx]! :: match s with
    | .branch test yes no => expr test ++ yes.flatMap arrayStmt ++ no.flatMap arrayStmt
    | .ifLength _ _ below full => below.flatMap arrayStmt ++ full.flatMap arrayStmt
    | .each _ _ body reverse limit =>
      (if limit.isSome then ["limited element scan"] else []) ++
      (if reverse then ["reverse element scan"] else []) ++ body.flatMap arrayStmt
    | .drain _ _ _ _ predicate _ body => expr predicate ++ body.flatMap arrayStmt
    | .indexed _ _ _ body | .prefixes _ _ body _ => body.flatMap indexStmt
    | .atIndex _ _ offset hit miss => expr offset ++ pathStmt (expr ·.1) hit ++ pathStmt (expr ·.1) miss
    | .bounded limit body =>
      (variants% V.RepeatBound)[limit.ctorIdx]! :: pathStmt (fun p => expr p.1) body
    | .descend _ _ body | .ascend _ _ body => pathStmt indexExpr body
    | .commit _ fields => fields.flatMap expr
    | .forward _ _ args => args.flatMap expr
    | .call _ _ args dest | .tryCall _ _ args dest =>
      (if dest.isSome then ["call into word"] else []) ++ args.flatMap expr
    | .set _ value => expr value
    | .partition _ _ predicate _ => expr predicate
    | .emit _ value guard => (if guard.isSome then "guarded emit" else "unconditional emit") :: expr value
    | .guardEq _ _ (some e) => "guard returns word" :: expr e
    | .ret (some e) => expr e
    | .guardEq _ _ none | .reserve _ | .mac _ _ _ | .push _ _ | .ret none => []

private def arrayFn (fn : ArrayFn) : List String :=
  let budget := match fn.budget with
    | none => ["array steps infer"]
    | some bound => "array steps at_most" :: cost bound
  let locals := fn.locals.flatMap fun (name, value) =>
    (if name.contains "." then "array state member" else "array local let") :: expr value
  (if fn.contract.isSome then ["capped contract"] else []) ++
    (match fn.inputs, fn.body with
     | [], [.ifLength ..] => ["named visit"]
     | _, _ => []) ++
    (if fn.returnsWord then ["returns word"] else []) ++
    (if fn.inputs.isEmpty then [] else ["read-only array parameter"]) ++
    (if fn.body.any (fun | .emit .. => true | _ => false) then ["emit outside scan"] else []) ++
    (match fn.inputs, fn.body with
     | _ :: _, .guardEq .. :: _ => ["stream entry guard"]
     | _, _ => []) ++
    (match fn.inputs, fn.body with
     | [_], [.each _ _ [.call ..] false none] | [_], [.each _ _ [.tryCall ..] false none] => ["batch helper call"]
     | _, _ => []) ++
    budget ++ locals ++ fn.body.flatMap arrayStmt

private def ownShape (s : OwnShape) : List String :=
  (variants% V.OwnShape)[s.ctorIdx]! :: match s with
    | .name _ => []
    | .pair l r =>
      let nested := match l, r with
        | .name _, .name _ => []
        | _, _ => ["nested owner"]
      nested ++ ownShape l ++ ownShape r

private def ownArg (arg : OwnArg) : List String :=
  [(variants% V.OwnArg)[arg.ctorIdx]!]

private partial def ownStmt (s : OwnStmt) : List String :=
  (variants% V.OwnStmt)[s.ctorIdx]! :: match s with
    | .owners _ shape => ownShape shape
    | .word _ e => expr e
    | .commit args => args.flatMap ownArg
    | .branch test yes no => expr test ++ yes.flatMap ownStmt ++ no.flatMap ownStmt
    | .scratch yes no => yes.flatMap ownStmt ++ no.flatMap ownStmt
    | .trim arg side => (variants% V.TrimEnd)[side.ctorIdx]! :: ownArg arg
    | .reserve arg | .fill arg | .save arg => ownArg arg
    | .checkpoint _ (some { source := .word arg, .. }) => ownArg arg
    | .checkpoint .. | .start => []
    | .advance _ edit => expr edit
    | .cancel | .take .. | .wrap .. | .reorder .. => []
    | .focus right body => (if right then "second owner" else "first owner") :: body.flatMap ownStmt
    | .cases side arms =>
      let feature := side.toList.map fun right => if right then "match second" else "match first"
      feature ++ arms.flatMap fun (_, body) => body.flatMap ownStmt
    | .call mode _ args =>
      (if mode == .contract then ["contract call"] else []) ++ args.flatMap ownArg
    | .borrow _ args => args.flatMap ownArg
    | .borrowInto path _ args _ =>
      (if path.isEmpty then [] else ["focused word loan"]) ++ args.flatMap ownArg
    | .borrowThen path _ args _ yes no =>
      (if path.isEmpty then [] else ["focused word loan"]) ++
        args.flatMap ownArg ++ yes.flatMap ownStmt ++ no.flatMap ownStmt

private partial def poolOp (op : Op) : List String :=
  let features := match op with
    | .word _ e | .assign _ e | .branch e .. => expr e
    | .bindOwner _ _ _ args =>
      args.flatMap expr ++ (if args.any (fun | .var _ => true | _ => false) then ["live owner argument"] else [])
    | .apply _ _ _ args delivery _ fallback =>
      let push := match delivery with | .push _ => true | _ => false
      [(variants% V.Delivery)[delivery.ctorIdx]!] ++ args.flatMap expr ++
      (if push then ["call then push"] else []) ++
      (if push && fallback.isSome then ["fallible word delivery"] else []) ++
      (if fallback.isSome then ["pool call fallback"] else [])
    | _ => []
  (variants% V.Op)[op.ctorIdx]! :: (features ++ op.children.flatMap poolOp)

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def get (result : Except String α) : IO α :=
  match result with
  | .ok x => pure x
  | .error msg => throw (IO.userError msg)

-- Compare the imported routines with an independent reference calculation.
-- Checking the encoded sequence too catches compensating encoder/decoder bugs.
private def verifyCodec (p : Pool) : IO Unit := do
  let table ← get (Borrow.link p)
  let applyPass := fun name args (b : Buffer) (cost depth : Nat) => do
    let ⟨f, vars⟩ ← get (Borrow.resolve table name args)
    let out := f.code.run b vars 0
    ensure (!out.full && out.work == cost && out.refund == 0 && out.peak.val == depth &&
      out.after.capacity == b.capacity && out.scratch == 0) s!"{name} violated its expected resource use"
    pure out.after
  let delta := fun (xs : List Nat) base =>
    (xs.zipWith (fun x prev => (x + radix - prev) % radix) (base :: xs))
  let edge := [0, 1, 2, radix / 2, radix - 2, radix - 1]
  let mut cases : List (List Nat) := [[], [0], [radix - 1],
    (List.range 257).map (fun i => (i * 2654435761) % radix)]
  for a in edge do
    for b in edge do
      for c in edge do
        cases := [a,b,c] :: cases
  for xs in cases do
    let n := xs.length
    let mut buf := Buffer.empty
    for x in xs do
      let some w := Word.ofNat? x | throw (IO.userError "invalid reference input")
      buf := (buf.push w).after
    for base in edge do
      let code ← applyPass "encode" [base] buf (9*n + 1) 0
      ensure (code.data.toList.map Fin.val == delta xs base) s!"wrong deltas for {xs} after {base}"
      let decoded ← applyPass "decode" [base] code (7*n + 1) 0
      ensure (decoded.data == buf.data) s!"decode failed for {xs} after {base}"
    let twice ← applyPass "encodeTwice" [] buf (18*n + 6) 1
    ensure (twice.data.toList.map Fin.val == delta (delta xs 0) 0) s!"wrong second differences for {xs}"
    let restored ← applyPass "decodeTwice" [] twice (14*n + 6) 1
    ensure (restored.data == buf.data) s!"second-order decode failed for {xs}"

-- Split the raw capture at the marker before subtracting. A zero produced
-- by calibration is a valid offset and must not truncate the pass.
private def verifyLevels (p : Pool) : IO Unit := do
  let table ← get (Borrow.link p)
  let edge := [0, 1, 2, radix / 2, radix - 2, radix - 1]
  let long := (List.range 257).map fun i => 1 + (i * 2654435761) % (radix - 1)
  let mut cases := [[], long, long.take 127 ++ [0] ++ long.drop 128]
  for a in edge do
    cases := [a] :: cases
    for b in edge do
      cases := [a,b] :: cases
      for c in edge do
        cases := [a,b,c] :: cases
  for xs in cases do
    let mut buf := Buffer.empty
    for x in xs do
      let some word := Word.ofNat? x | throw (IO.userError "invalid test phase")
      buf := (buf.push word).after
    let valid := xs.takeWhile (· != 0)
    let suffix := xs.drop valid.length
    for fallback in [0, 8, radix / 2, radix - 1] do
      let origin := valid.head?.getD fallback
      let expected := (valid.map fun x => (x + radix - origin) % radix) ++ suffix
      let firstWork := if xs.isEmpty then 3 else 5
      let subtractWork := 1 + 6 * valid.length + (if suffix.isEmpty then 0 else 3)
      let label := s!"capture {xs} with fallback {fallback}"
      let ⟨first, args⟩ ← get (Borrow.resolve table "firstPhase" [fallback])
      let head := first.code.run buf args 0
      ensure (head.result.word?.map Fin.val == some origin && head.after.data == buf.data &&
        first.code.bound.eval xs.length == 5 && head.work == firstWork && head.refund == 5 - firstWork)
        s!"firstPhase returned the wrong origin or charge for {label}"
      let ⟨calibrate, args⟩ ← get (Borrow.resolve table "calibrate" [fallback])
      let out := calibrate.code.run buf args 0
      let reservation := 6 * xs.length + 13
      let spent := 7 + firstWork + subtractWork
      ensure (out.result.word?.map Fin.val == some origin && out.after.data.toList.map Fin.val == expected)
        s!"wrong calibrated origin or samples for {label}"
      ensure (!out.full && out.scratch == 0 && out.after.capacity == buf.capacity &&
        calibrate.code.bound.eval xs.length == reservation && out.peak.val == 1 &&
        out.work == spent && out.refund == reservation - spent) s!"wrong calibration charge for {label}"

-- Vary the seed, the appended word, and the availability of space. Use
-- an unbounded sum as the oracle, independent of the nested word loops.
private def verifyJournal (p : Pool) : IO Unit := do
  let table ← get (Borrow.link p)
  let mut buf := Buffer.empty
  let mut total := 0
  for n in [:17] do
    let grows := n == buf.capacity
    let space := if grows then max 1 (2 * n) else 0
    for item in [0, 1, 42, radix - 1] do
      for (name, args, seed, overhead) in [
          ("append", [item, 0], 0, 0), ("append", [item, 1], 1, 0),
          ("append", [item, radix - 1], radix - 1, 0), ("appendRecord", [item], 0, 4)] do
        let ⟨fn, vars⟩ ← get (Borrow.resolve table name args)
        let out := fn.code.run buf vars space
        let label := s!"{name} with n={n}, seed={seed}, item={item}"
        let some value := out.result.word? | throw (IO.userError s!"missing result for {label}")
        let bound := 5*n*n + n + 14 + overhead
        let work := 5*n + 14 + overhead + (if grows then n else 0)
        ensure (!out.full && (total + seed + item + value.val) % radix == 0 &&
          out.after.data.toList.map Fin.val == buf.data.toList.map Fin.val ++ [item] &&
          out.after.capacity == (if grows then space else buf.capacity)) s!"wrong append for {label}"
        ensure (fn.code.bound.eval n == bound && out.work == work && out.refund == bound - work &&
          out.scratch == (if grows then n else 0) && out.peak.val == (if overhead == 0 then 1 else 2))
          s!"wrong receipt for {label}"
        if grows then
          let refused := fn.code.run buf vars (space - 1)
          ensure (refused.full && refused.result.word?.isNone && refused.after.data == buf.data &&
            refused.after.capacity == buf.capacity && refused.scratch == 0 &&
            refused.work == 2 + overhead && refused.refund == bound - (2 + overhead) &&
            refused.peak.val == (if overhead == 0 then 0 else 1)) s!"wrong refusal for {label}"
    let value := (n * 2654435761 + radix - 1) % radix
    let some word := Word.ofNat? value | throw (IO.userError "invalid journal word")
    buf := (buf.push word).after
    total := total + value

-- Check the defining equation over unbounded naturals. This catches
-- dropped carries without duplicating the V accumulator expression.
private def verifyPacket (p : Pool) : IO Unit := do
  let table ← get (Borrow.link p)
  let words := [0, 1, radix / 2, radix - 1]
  let mut cases := [[], List.replicate 257 (radix - 1)]
  for x in words do
    for y in words do
      for z in words do
        cases := [x,y,z] :: cases
  for xs in cases do
    let mut buf := Buffer.empty
    for x in xs do
      let some word := Word.ofNat? x | throw (IO.userError "invalid packet word")
      buf := (buf.push word).after
    for seed in words do
      let ⟨checkword, args⟩ ← get (Borrow.resolve table "checkword" [seed])
      let out := checkword.code.run buf args 0
      let some check := out.result.word? | throw (IO.userError "missing packet check word")
      ensure ((seed + xs.sum + check.val) % radix == 0 && out.after.data == buf.data &&
        out.work == 5 * xs.length + 5 && out.refund == 0 && out.peak.val == 0)
        s!"wrong check word or charge for {xs} with seed {seed}"

private def verifyBorrowUpdate (pool : Pool) : IO Unit := do
  let table ← get (Borrow.link pool)
  let maxWord := radix - 1
  for words in [[], [1], [maxWord], [0, 1], [maxWord, maxWord], [1, 2, 3], [0, 0, 0, 1]] do
    let mut buf := Buffer.empty
    for value in words do
      let some word := Word.ofNat? value | throw (IO.userError s!"invalid test word {value}")
      buf := (buf.push word).after
    let grows := buf.data.size == buf.capacity
    let space := if grows then max 1 (2 * buf.capacity) else 0
    for (factor, addend) in [(0, 0), (1, 1), (10, 7), (maxWord, maxWord)] do
      let ⟨update, args⟩ ← get (Borrow.resolve table "update" [factor, addend])
      let label := s!"update {words} with {factor}, {addend}"
      let bound := update.code.bound.eval buf.data.size
      let out := update.code.run buf args space
      let work := 4 + 2 * buf.data.size + (if grows then buf.data.size else 0)
      ensure (!out.full && out.after.toNat == buf.toNat * factor + addend &&
        out.work == work && out.refund == bound - work) s!"{label} computed the wrong result or charge"
      if grows then
        for available in [0, space - 1] do
          let denied := update.code.run buf args available
          ensure (denied.full && denied.after.data == buf.data && denied.after.capacity == buf.capacity &&
            denied.scratch == 0 && denied.work == 2 && denied.refund == bound - 2)
            s!"{label} altered the array or mischarged a reservation with {available} free cells"

private def streamBuffer (values : List Nat) (spare : Nat := 0) : IO Buffer := do
  let mut buf := Buffer.empty
  for value in values ++ List.replicate spare 0 do
    let some word := Word.ofNat? value | throw (IO.userError s!"invalid stream test word {value}")
    buf := (buf.push word).after
  for _ in [:spare] do
    if filled : 0 < buf.data.size then
      buf := buf.pop filled
    else
      throw (IO.userError "could not prepare spare stream capacity")
  return buf

-- Work out the allocation history from lengths alone. The old allocation
-- stays live during growth, and each of its initialized words is copied.
private def streamAllocation (length capacity added : Nat) : Nat × Nat × Nat := Id.run do
  let mut cap := capacity
  let mut peak := cap
  let mut resizeWork := 0
  for i in [:added] do
    let size := length + i
    if size == cap then
      let next := max 1 (2 * cap)
      peak := max peak (cap + next)
      resizeWork := resizeWork + 1 + size
      cap := next
  return (cap, peak, resizeWork)

private def streamDestinations : List (List Nat × Nat) :=
  [([], 0), ([], 7), ([23], 0), ([7, 0, radix - 1], 5)]

private def verifyStream (f : Borrow.StreamFn) (args : Vector Word f.decl.params.length)
    (dst : Buffer) (inputs : List Buffer) (appended : List Nat) (word planning budget : Nat)
    (label : String) : IO Unit := do
  let (cap, peak, copy) := streamAllocation dst.data.size dst.capacity appended.length
  let space := peak - dst.capacity
  let out := f.run dst inputs args space
  let expected := dst.data.toList.map Fin.val ++ appended
  let n := dst.data.size + (inputs.map (·.data.size)).sum
  ensure (out.result.word?.map Fin.val == some word && out.after.data.toList.map Fin.val == expected)
    s!"wrong stream output or result for {label}"
  ensure (out.after.capacity == cap && out.scratch == peak - cap &&
    out.after.capacity + out.scratch == peak) s!"wrong stream allocation peak for {label}"
  -- Materialization repeats the planning charges, then pays resize work and
  -- the scalar exit. Refusal pays planning and the two checks only.
  ensure (out.work == 2 * planning + copy + 3 && f.bound.eval n == budget && out.work ≤ budget)
    s!"wrong stream work or budget for {label}"
  if space > 0 then
    for available in [0, space - 1] do
      let refused := f.run dst inputs args available
      ensure (refused.result.isFull && refused.result.word?.isNone && refused.after.data == dst.data &&
        refused.after.capacity == dst.capacity && refused.scratch == 0 && refused.work == planning + 2)
        s!"stream refusal changed the owner or mischarged planning for {label}, space {available}"

private def verifyConcatenate (pool : Pool) : IO Unit := do
  let table ← get (Borrow.link pool)
  let cases := [[], [0], [17, 240], [1, 255, 256, radix - 1], [radix - 1, radix - 1],
    (List.range 257).map fun i => (i * 2654435761) % radix]
  let inputs ← cases.mapM fun words => do
    let input ← streamBuffer words
    pure (words, input)
  for (initialWords, spare) in streamDestinations do
    let dst ← streamBuffer initialWords spare
    for (xs, first) in inputs do
      for (ys, second) in inputs do
        for seed in [0, 1, 255, radix - 1] do
          let ⟨f, args⟩ ← get (Borrow.resolveStream table "appendChecked" "dst" ["first", "second"] [seed])
          let appended := xs ++ ys
          let m := appended.length
          let checksum := if m == 0 then seed else (seed + xs.sum + ys.sum) % 256
          verifyStream f args dst [first, second] appended checksum (6 + 9*m)
            (21 * (initialWords.length + m) + 15)
            s!"concatenation of {xs.length} and {ys.length} words with seed {seed}, destination {initialWords}/{spare}"

private def verifyFraming (pool : Pool) : IO Unit := do
  let table ← get (Borrow.link pool)
  let cases := [[], [0], [1], [0, 0], [0, 1, 0], List.replicate 257 0, List.replicate 129 (radix - 1),
    (List.range 257).map fun i => if i % 3 == 0 then 0 else (i * 2654435761) % radix]
  let ⟨f, args⟩ ← get (Borrow.resolveStream table "stuffFrame" "dst" ["payload"] [])
  for (initialWords, spare) in streamDestinations do
    let dst ← streamBuffer initialWords spare
    for xs in cases do
      let input ← streamBuffer xs
      let appended := (xs.flatMap fun x => if x == 0 then [0, 0] else [x]) ++ [0, 1]
      let zeroes := (xs.filter (· == 0)).length
      verifyStream f args dst [input] appended xs.length (7 + 8*xs.length + 2*zeroes)
        (26 * (initialWords.length + xs.length) + 23)
        s!"stuffing {xs.length} words with {zeroes} zeroes, destination {initialWords}/{spare}"

private def sameArrayEffect (direct : Borrow.Completion r) (inline : Borrow.Completion s)
    (before after : Buffer) (directScratch inlineScratch : Nat) : Bool :=
  direct.isFull == inline.isFull && direct.word? == inline.word? &&
    before.data == after.data && before.capacity == after.capacity && directScratch == inlineScratch

private def verifyInlineArrays (pool : Pool) (direct : Borrow.Table) : IO Unit := do
  if pool.functions.isEmpty then return
  let inline ← get (Borrow.linkWith true pool)
  let cases : List (List Nat × Nat × Nat) := [([], 0, 0), ([0], 0, 1),
    ([7, radix - 1, 0], 2, radix - 1)]
  for (words, spare, seed) in cases do
    let dst ← streamBuffer words spare
    let argsFor := fun count => (List.range count).map fun i => (seed + i) % radix
    for f in direct.functions do
      let name := f.decl.name
      let args := argsFor f.decl.params.length
      let ⟨source, sourceArgs⟩ ← get (Borrow.resolve direct name args)
      let ⟨target, targetArgs⟩ ← get (Borrow.resolve inline name args)
      ensure (target.code.depth ≤ source.code.depth) s!"inlining increased the frame bound of {name}"
      for space in [0, 2, 64] do
        let lhs := source.code.run dst sourceArgs space
        let rhs := target.code.run dst targetArgs space
        let label := s!"{name} on {words} with args {args}, capacity {dst.capacity}, space {space}"
        ensure (sameArrayEffect lhs.result rhs.result lhs.after rhs.after lhs.scratch rhs.scratch)
          s!"inlining changed the result or storage effect of {label}"
        ensure (rhs.work ≤ lhs.work && rhs.peak.val ≤ lhs.peak.val)
          s!"inlining increased work or active frames for {label}"
    for f in direct.streams do
      let name := f.decl.name
      let args := argsFor f.decl.params.length
      let indices := List.range f.decl.inputs.length
      let names := indices.map fun i => s!"input{i}"
      let readers ← indices.mapM fun i =>
        streamBuffer (if seed == 0 then [] else if i % 2 == 0 then [0, 1, radix - 1] else [9, 0, 0, 7])
      let ⟨source, sourceArgs⟩ ← get (Borrow.resolveStream direct name "dst" names args)
      let ⟨target, targetArgs⟩ ← get (Borrow.resolveStream inline name "dst" names args)
      ensure (target.depth ≤ source.depth) s!"inlining increased the frame bound of {name}"
      for space in [0, 2, 64] do
        let lhs := source.run dst readers sourceArgs space
        let rhs := target.run dst readers targetArgs space
        let label := s!"{name} on {words} with args {args}, capacity {dst.capacity}, space {space}"
        ensure (sameArrayEffect lhs.result rhs.result lhs.after rhs.after lhs.scratch rhs.scratch)
          s!"inlining changed the result or storage effect of {label}"
        ensure (rhs.work ≤ lhs.work && rhs.peak.val ≤ lhs.peak.val)
          s!"inlining increased work or active frames for {label}"

-- Exercise every function independently, including helpers in pool and terminal
-- files. The producer and its two lowerings must agree on the returned register.
private def runFunctions (decls : List Decl) : IO Unit := do
  for backend in [Backend.direct, { Backend.direct with inlineCalls := true }] do
    for e in ← get (Sharing.checkAndLower backend decls) do
      for n in [0, 1, 4] do
        for x in [0, 1, 7] do
          for summary in [e.source.toSummary, e.target] do
            let fuel := summary.bound.eval n x
            let some (y, left) := summary.code.runStack n summary.frames x fuel
              | throw (IO.userError s!"{e.source.name} exhausted its advertised budget")
            let label := s!"{e.source.name}({n}, {x})"
            ensure (y == e.source.code.effect n x) s!"{label} changed result"
            ensure (left + summary.code.work n x == fuel) s!"{label} mispriced"
            if let some receipt := summary.receipt then
              ensure (left + receipt.cost.eval n y == fuel) s!"{label} wrong receipt"

private def verifyAlgorithms {t : Terminal} (r : Terminal.Ready t) : IO Unit := do
  let start := Terminal.startSession r
  let run := fun session line => get (Terminal.respond r session line)
  let expect := fun session line answer => do
    let out ← run session line
    ensure (out.lines == [answer]) s!"{line} expected {answer}, got {out.lines}"
  let operands := [0, 1, 2, 12, 35, 462, 1071, 514229, 832040, 999999, 1000000]
  for a in operands do
    let s ← run start s!"a {a}"
    for b in operands do
      expect (← run s s!"b {b}") "gcd" s!"gcd {Nat.gcd a b}"
    let sum := (toString a).toList.foldl (fun acc c => acc + (c.toNat - '0'.toNat)) 0
    expect start s!"digits {a}" s!"digit sum {sum}"
  let mut pair := (0, 1)
  for i in [:31] do
    expect start s!"fib {i}" s!"fib {pair.1}"
    pair := (pair.2, pair.1 + pair.2)
  for i in [:10001] do
    let root := Nat.sqrt i
    expect start s!"square {i}" (if root * root == i then s!"square root {root}"
      else "Not a perfect square.")

private def cli (args : Array String) (input : String := "") : IO String :=
  IO.Process.run { cmd := ".lake/build/bin/v", args } (some input)

private def replay {t : Terminal} (r : Terminal.Ready t) (file : FilePath)
    (scripts : List FilePath) : IO Unit := do
  let mut seen := []
  for script in scripts do
    let input ← IO.FS.readFile script
    let expected ← IO.FS.readFile (script.withExtension "out")
    let actual ← cli #["play", file.toString] input
    ensure (actual == expected) s!"{script} output differs from transcript:\n{actual}"
    let mut session := Terminal.startSession r
    for line in input.splitOn "\n" do
      let command := line.trimAscii.toString
      if command.isEmpty then continue
      session ← get (Terminal.respond r session command)
      seen := (command.takeWhile (!·.isWhitespace)).toString :: seen
    ensure session.stopped s!"{script} ended before stop or quit"
  for h in t.handlers do
    ensure (seen.contains h.name) s!"no script exercises 'on {h.name}'"
  if file.toString == "examples/algorithms/algorithms.v" then verifyAlgorithms r

-- A nominal cap can have slack. Reducing it below the largest inferred
-- handler requirement must fail even if no replay takes that expensive path.
private def checkLimits {t : Terminal} (env : List Entry) (r : Terminal.Ready t) : IO Unit := do
  let events := r.startup :: r.commands.map (·.2.2)
  let steps := events.foldl (fun n e => max n e.block.steps) 0
  let frames := events.foldl (fun n e => max n e.block.frames) 0
  if steps > 0 then
    let .error _ := Terminal.compile env { t with steps := steps - 1 }
      | throw (IO.userError "accepted insufficient event budget")
  if frames > 0 then
    let .error _ := Terminal.compile env { t with frames := frames - 1 }
      | throw (IO.userError "accepted insufficient event frames")

private def runExample (file : FilePath) (scripts : List FilePath) :
    IO (List String × List FilePath × List (FilePath × String)) := do
  let (decls, driver, origins) ← Library.loadWithOrigins file
  unless scripts.isEmpty do
    let .terminal _ := driver | throw (IO.userError "only terminals accept replay scripts")
  if file.toString == "examples/over-budget.v" then
    let .error message := check decls | throw (IO.userError "underfunded example accepted")
    ensure (message.contains "cannot prove 2 ≤ 1") message
    return ([], [], [])
  let env ← get (check decls)
  runFunctions decls
  let _ ← cli #["check", file.toString]
  let common := (variants% V.Driver)[driver.ctorIdx]! :: decls.flatMap decl
  match driver with
  | .none => return (common, [], [])
  | .pool p =>
    let direct ← get (Borrow.link p)
    verifyInlineArrays p direct
    let trace ← cli #["trace", file.toString]
    ensure (trace == (← IO.FS.readFile (file.withExtension "out"))) s!"unexpected trace:\n{trace}"
    let lines := trace.splitOn "\n"
    let (_, localPool) ← get (parsePool (← IO.FS.readFile file))
    -- Owned calls can reach borrowed routines. Traverse both lists in
    -- reverse link order, starting at the actual traced entry points.
    let mut reached := (p.owners.map OwnFn.name ++ p.functions.map ArrayFn.name).filter
      fun name => lines.any (·.startsWith s!"call {name}(")
    let mut loans := []
    for fn in p.owners.reverse do
      if reached.contains fn.name then
        for ref in fn.body.flatMap OwnStmt.references do
          match ref with
          | .owner _ name => reached := name :: reached
          | .array name =>
            reached := name :: reached
            loans := name :: loans
          | .typeName _ => pure ()
    let arrayLoans := direct.functions.filterMap fun f =>
      if loans.contains f.decl.name then
        some (match f.impl with
          | .fixed _ => "fixed array loan"
          | .growing _ => "growing array loan")
      else none
    let streamLoans := direct.streams.filterMap fun f =>
      if loans.contains f.decl.name then
        some (if f.decl.contract.isSome then "contract loan"
              else if f.commit.isSome then "commit loan" else "stream loan")
      else none
    for fn in p.functions.reverse do
      if reached.contains fn.name then
        reached := fn.calls ++ reached
    for fn in localPool.functions do
      ensure (reached.contains fn.name) s!"no traced entry point reaches '{fn.name}'"
    for fn in localPool.owners do
      ensure (reached.contains fn.name) s!"no traced entry point reaches '{fn.name}'"
    let imports := if localPool.imports.isEmpty then [] else ["library import"]
    if file.toString == "examples/borrow.v" then verifyBorrowUpdate p
    if file.toString == "examples/library/packet.v" then verifyPacket p
    let covered := p.functions.filter (fun fn => reached.contains fn.name)
    let coveredOwners := p.owners.filter (fun fn => reached.contains fn.name)
    let typeFeatures := p.types.filterMap fun t =>
      if coveredOwners.any (fun f => f.input.names.contains t.name || f.output.names.contains t.name) then
        some (if t.publicCases then "public exits" else "opaque linear type")
      else none
    let measures := coveredOwners.flatMap fun fn => fn.measures.map fun claim =>
      (variants% V.MeasureSource)[claim.source.ctorIdx]!
    let definitions := p.types.flatMap fun t =>
      if coveredOwners.any (fun f => f.input.names.contains t.name || f.output.names.contains t.name) then
        t.measures.map (fun m => m.source ++ " measure")
      else []
    let proofs := coveredOwners.flatMap fun fn => fn.hints.map fun hint =>
      if hint.guard.isNone then "owner caps"
      else if let some (_, .var _) := hint.guard then "owner parameter equality"
      else if hint.grant.isNone && hint.extra.isNone && hint.frames.isNone &&
          hint.debit.isNone && hint.growth.isNone then "owner split"
      else "conditional owner caps"
    let caps := coveredOwners.flatMap fun fn => fn.hints ++ fn.exitBudgets.map Prod.snd
    let residuals := (if coveredOwners.any (·.progress.isSome) then ["progress promise"] else []) ++
      (if caps.any (·.debit.isSome) then ["net debit cap"] else []) ++
      (if caps.any (·.growth.isSome) then ["growth cap"] else [])
    return (common ++ imports ++ arrayLoans ++ streamLoans ++ typeFeatures ++ measures ++ definitions ++
      proofs ++ residuals ++ covered.flatMap arrayFn ++
      coveredOwners.flatMap (fun fn => ownShape fn.input ++ ownShape fn.output ++ fn.body.flatMap ownStmt) ++ p.body.flatMap poolOp,
      [file.withExtension "out"],
      origins.filterMap fun (file, name) =>
        if reached.contains name then some (file, ModuleName.spelling name) else none)
  | .terminal t =>
    let ready ← get (Terminal.compile env t)
    ensure (!scripts.isEmpty) "terminal needs a replay"
    checkLimits env ready
    replay ready file scripts
    return (common ++ stmt t.start ++ t.handlers.flatMap (stmt ·.body),
      scripts.map (·.withExtension "out"), [])

-- Host-only sink owners have no constructor in a closed pool. Exercise
-- both policy entries directly using the same admitted pair as the driver.
private def checkRoutes : IO (List (FilePath × String)) := do
  let file ← IO.FS.realPath "examples/io/redirect.vlib"
  let (_, .pool p) ← Library.load file | throw (IO.userError "expected redirect library")
  let mut called := []
  for name in ["reroute", "intact"] do
    let h ← get (Pipe.link p "numbered" (some "resumeLine") (some "cancelLine") (some name))
    let plan ← get (Pipe.estimate h 12)
    let some policy := h.recovery | throw (IO.userError "missing recovery callback")
    let limits : Pipe.Limits := ⟨12, plan.grant, plan.frames⟩
    for sent in [:12] do
      let d ← get (Pipe.recover policy limits .start sent (12 - sent))
      let swap := name == "reroute" || sent == 0
      ensure (d.retry == swap && d.routes.alternate == swap) s!"{name} at offset {sent}"
      ensure (d.receipt.result.held == 0 && d.receipt.result.cells == 2)
        s!"{name} changed the sink footprint"
    called := (file, name) :: called
  return called

def run : IO Unit := do
  let paths := (← FilePath.walkDir "examples").toList
  let sources := paths.filter (·.extension == some "v")
  let libraries := paths.filter (·.extension == some "vlib")
  let mut progress := []
  for lib in libraries do
    let _ ← cli #["check", lib.toString]
    let (_, .pool p) ← Library.load lib | throw (IO.userError "expected library pool")
    let direct ← get (Borrow.link p)
    -- A nonzero allowance must come from a save or a public promise
    -- on a contract call. A linked call retains its actual allowance.
    let mut possible := []
    let mut published := []
    for fn in direct.owners do
      let body := fn.decl.body
      let saves := (body.flatMap ownStmt).contains "V.OwnStmt.save"
      let inherited := (body.flatMap OwnStmt.references).any fun
        | .owner mode name => possible.contains name || (mode == .contract && published.contains name)
        | .array _ | .typeName _ => false
      ensure (!fn.mayRequireSpace || saves || inherited)
        s!"{lib}: incorrect progress classification for '{fn.decl.name}'"
      if saves || inherited then possible := fn.decl.name :: possible
      if fn.progress.any (fun r => !r.dominated (.const 0)) then
        published := fn.decl.name :: published
      progress := (fn.decl.origin, ModuleName.spelling fn.decl.name, fn.mayRequireSpace) :: progress
    verifyInlineArrays p direct
    if lib.toString == "examples/library/codec.vlib" then verifyCodec p
    if lib.toString == "examples/library/levels.vlib" then verifyLevels p
    if lib.toString == "examples/library/journal.vlib" then verifyJournal p
    if lib.toString == "examples/library/concatenate.vlib" then verifyConcatenate p
    if lib.toString == "examples/library/framing.vlib" then verifyFraming p
  let inputs := paths.filter (·.extension == some "in")
  let outputs := paths.filter (·.extension == some "out")
  let mut seen := []
  let mut expected := []
  let mut used := []
  let mut called ← checkRoutes
  for file in sources do
    let stem := (file.withExtension "").toString
    let scripts := inputs.filter fun f =>
      f == file.withExtension "in" || f.toString.startsWith (stem ++ "-")
    try
      let (features, transcripts, functions) ← runExample file scripts
      called := functions ++ called
      expected := transcripts ++ expected
      seen := features ++ seen
      used := scripts ++ used
    catch err => throw (IO.userError s!"{file}: {err}")
  for lib in libraries do
    let path ← IO.FS.realPath lib
    let (_, _, owners, functions, _) ← get (parseModule (← IO.FS.readFile lib))
    for fn in functions do
      ensure (called.contains (path, fn.name)) s!"{lib}: no traced client reaches '{fn.name}'"
    for fn in owners do
      ensure (called.contains (path, fn.name)) s!"{lib}: no traced client reaches '{fn.name}'"
  ensure (used.length == inputs.length && used.Nodup) "each .in needs exactly one example"
  ensure expected.Nodup "each .out needs exactly one owner"
  for file in outputs do
    ensure (expected.contains file) s!"{file} has no corresponding replay or pool"
  let missing := required.filter (!seen.contains ·)
  ensure missing.isEmpty s!"add working examples for {missing}"
  let distinct := progress.eraseDups
  let certified := distinct.countP (fun row => !row.2.2)
  IO.println s!"Proved progress at every free-space allowance for {certified}/{distinct.length} owning library functions."
  let libraryCount := if libraries.length == 1 then "1 library" else s!"{libraries.length} libraries"
  IO.println s!"Exercised {sources.length} programs, {libraryCount}, {inputs.length} sessions, {required.length} syntax features."

end Workloads
