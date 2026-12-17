import V.Portable
import V.Next

open V V.Named V.Store V.Static

-- Even under a branch and a sequence, a real direct call cannot be
-- discharged with the empty specification from the project review.
example (p : Procedure) :
    ¬ CoversCalls (Block.seq (.branch p.invoke p.invoke) .skip) [] := by
  intro h
  have absent := h _ (.inl (.inr rfl))
  exact List.not_mem_nil absent

example (p : Procedure) : CoversCalls p.invoke [p] := by
  intro c site
  cases site
  exact List.mem_cons_self

-- An opaque supplier returns an array. The client must pay for dropping
-- whatever was returned. It never sees the contents or allocation policy.
private def supplier : Signature :=
  ⟨"make",[],[("a",.buffer)],⟨4,⟨.lit 30,⟨15,0⟩,⟨1,0⟩⟩⟩,[]⟩

private def client {api : List Signature} (pub : supplier ∈ api) : Prog (Import api) Unit Unit :=
  .seq (.prim (.invoke supplier pub))
    (.seq (.first (.prim (.localOp (i := .buffer) (j := .unit) .drop))) .ununit)

private def promise : Contract Unit Unit :=
  ⟨fun _ _ => True,fun _ _ r => r.2.Fits ⟨31,15,1⟩ ∧ r.2.cells.net = 0 ∧ r.2.frames.net = 0⟩

private theorem verified {api : List Signature} (pub : supplier ∈ api) :
    (client pub).Verified Import.rules promise := by
  intro a s _
  refine ⟨trivial,?_⟩
  rintro ⟨⟨b,u⟩,work⟩ h
  refine ⟨trivial,?_⟩
  rintro r hr
  change r = sem Op.drop b _ at hr
  subst r
  simp only [Import.rules,Signature.contract,supplier,Bill.budget,Loan.Bound.eval,Usage.Fits,layout,
    Kind.measure,pair,unitSize,bufferSize,Balanced,Usage.Valid,Demand.Valid] at h
  simp only [Prog.wp, Prog.transform, promise, Prog.follow, sem, release, Usage.Fits, Usage.seq, Usage.zero,
    Demand.seq,Demand.ofGate,Demand.zero]
  omega

-- A successful source comparison discharges every supplier-side obligation.
example (impl spec : List Procedure) (pub : supplier ∈ spec.map Procedure.signature)
    (ok : conforms impl spec = true) :
    promise.Models (((client pub).link (Import.table (Import.resolve impl spec ok))).run sem) :=
  Import.substitute (verified pub) ok

private def probe (src : String) : Except String Nat := do
  let ts ← Scalar.lex src
  match procedures {} ts with
  | .error e => throw e
  | .ok (ps,[]) =>
    if h : ps.any supplier.accepts = true then
      let a := supplier.resolve ps h
      let r := (a.code.run sem () 15)
      return r.1.1.data.length
    throw "contract mismatch"
  | _ => throw "expected procedure library"

-- Compile a client once. Only replace the grandchild procedure, leaving
-- the same already elaborated client and middle procedure in place.
private def sources (path : String) (src : Option String := none) : IO (List Modules.SourceFile) := do
  if let some text := src then
    let tokens ← IO.ofExcept (Scalar.lex text)
    return [{path := path, imports := [], tokens}]
  IO.ofExcept (← Modules.graph path)

private def exerciseLink : IO Unit := do
  let provider (n : Nat) := "proc put(array a) { push a " ++ toString n ++ "; }"
  let .ok base := Modules.elaborate (← sources "base.vlib" (some (provider 7)))
    | throw (IO.userError "cannot elaborate base")
  let .ok next := Modules.elaborate (← sources "next.vlib" (some (provider 42)))
    | throw (IO.userError "cannot elaborate next")
  unless conforms next.procs base.procs do throw (IO.userError "incompatible prices")
  let .ok root := Modules.elaborate (← sources "client.v" (some (provider 7 ++ "
    proc middle(array a) { call put(a); }
    pool { array a; call middle(a); drop a; }")))
    | throw (IO.userError "cannot elaborate root")
  let .ok parsed := parsePool root | throw (IO.userError "bad client")
  let p := parsed.block
  let u := p.portableQuote
  let b : Budget := ⟨u.steps.peak, u.cells.peak, u.frames.peak⟩
  for (env, want) in [(Providers.original, 7), (Providers.select next.procs, 42)] do
    let q := p.link env
    unless p.portableCheck b && (q.admit sem () b).isSome do
      throw (IO.userError "portable budget did not admit replacement")
    unless (drops q b.cells).map (·.data) == [[want]] do
      throw (IO.userError "missing transitive substitution")

  let .ok old := Modules.elaborate (← sources "examples/batch/offsets-first.vlib")
    | throw (IO.userError "cannot elaborate old")
  let .ok swapped := Modules.elaborate (← sources "examples/batch/records-first.vlib")
    | throw (IO.userError "cannot elaborate swapped")
  unless conforms swapped.procs old.procs do throw (IO.userError "incompatible batch prices")
  let .ok batch := Modules.elaborate (← sources "examples/batch/retry.v")
    | throw (IO.userError "cannot elaborate batch")
  let .ok retry := parsePool batch | throw (IO.userError "bad batch client")
  let body := retry.block
  let linked := body.link (Providers.select swapped.procs)
  unless (drops body.code 5).map (·.data) == [[],[42,42]] &&
      (drops linked 5).map (·.data) == [[],[]] do
    throw (IO.userError "expected a delivery difference at five cells")

-- An actual handoff through an exported interface. Supply an arbitrary
-- provider with an accepted signature, and ask only for the public quote.
private def exerciseNext : IO Unit := do
  let .ok lib := Modules.elaborate (← sources "examples/lib/drain.vlib")
    | throw (IO.userError "cannot load Drain")
  let owner := Kind.sealed "Drain" .buffer
  for action in [Method.resume, Method.cancel] do
    let contract ← IO.ofExcept (nextContract lib.types lib.procs owner action)
    let handle : owner.denote := Buffer.ofList [10,20,30]
    let args : contract.Words := Vector.replicate _ 0
    let b := contract.budget handle
    if h : lib.procs.any contract.signature.accepts then
      let provider := contract.signature.resolve lib.procs h
      let some (_, receipt) := contract.dispatch provider handle args b
        | throw (IO.userError "method refused its own quote")
      unless decide (receipt.Fits b) && receipt.frames.net == 0 do
        throw (IO.userError "unexpected handle receipt")
      let ok := ((contract.test b).code.run sem handle 0).1
      let short := ((contract.test {b with frames := 0}).code.run sem handle 0).1
      unless ok.isLeft && short.isRight do throw (IO.userError "incorrect fit branch")
    else throw (IO.userError "method does not satisfy its published signature")

def main : IO Unit := do
  exerciseNext
  exerciseLink
  for (body,length) in [("array a;",0), ("array a; push a 8; push a 3;",2)] do
    let n ← IO.ofExcept (probe ("proc make() returns (array a) { " ++ body ++ " }"))
    unless n == length do throw (IO.userError "wrong implementation")
  let .error "contract mismatch" := probe "proc make() returns (array a) { array a; repeat 5 { push a 0; } }"
    | throw (IO.userError "accepted excessive growth")
  IO.println "Open procedure imports and client substitution passed."
