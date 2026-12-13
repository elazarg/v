import V

open V

namespace Workloads.Flow

private def get (r : Except String α) : IO α :=
  match r with
  | .ok x => pure x
  | .error e => throw (IO.userError e)

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"flow inference: {msg}")

private def loadPool (path : String) : IO Pool := do
  let (_, .pool p) ← Library.load path | throw (IO.userError "expected a pool")
  return p

/-- Independent finite measurements of the existing client. Hold capacity
    and width fixed while varying initialized length and available space.
    The last allowance exceeds both possible growth requests. -/
private def retry : IO Unit := do
  let table ← get (Borrow.link (← loadPool "examples/library/tickets-retry.v"))
  let mut trials := 0
  let mut grantTight := 0
  let mut peakTight := 0
  let mut splitGrantTight := 0
  let mut splitPeakTight := 0
  for c in [0:7] do
    for w in [0:11] do
      let ⟨f, words⟩ ← get (Linear.resolve table.owners "writeRun" [w,7])
      let price := f.flow.summary
      let grant := price.grant.eval c words
      let peak := price.peak.eval c words
      ensure (grant == max (c + 17) (c + w + 10) && peak == max (2*c) (c + max w 1))
        s!"unexpected price at capacity {c}, width {w}"
      ensure (grant < 4*c + 2*w + 18 && peak ≤ 8*c + 3*w + 1)
        "regressed relative to the original affine analysis"
      let selected := (f.forWords words).summary
      let chosenGrant := selected.grant.eval c words
      let chosenPeak := selected.peak.eval c words
      let expected := match w with
        | 0 => (10, 0)
        | 1 => (max 13 (c + 11), max (2*c) (c + 1))
        | _ => (grant, peak)
      ensure ((chosenGrant, chosenPeak) == expected)
        s!"wrong conditional price for capacity {c}, width {w}: {chosenGrant}, {chosenPeak}"
      let cases := f.certificates.filter fun cert => cert.guard.active words && cert.guard != .always
      ensure (cases.length == (if w ≤ 1 then 1 else 0)) "unexpected published retry cases"
      for cert in cases do
        let published := (f.flow.under cert.guard).summary
        ensure ((published.grant.eval c words, published.peak.eval c words) == expected)
          "published case differs from concrete pricing"
      let mut maxNeed := 0
      let mut maxPeak := 0
      for n in [0:c+1] do
        let b : Buffer := ⟨Array.replicate (min n c) ⟨9, by decide⟩, c, by simp; omega⟩
        let s := Store.empty.put "a" (.buffer b) (by decide)
        for space in [0:max (2*c) (c + max w 1) + 2] do
          let t ← get (Pool.quote [] s (.bindOwner "a" "writeRun" "a" [.lit w, .lit 7]) table space)
          let extra := t.after.cells + t.scratch - s.cells
          ensure (t.need ≤ grant && extra ≤ peak && t.frames ≤ price.depth)
            s!"underestimate for {c}, {w}, {n}, {space}"
          ensure (t.need ≤ chosenGrant && extra ≤ chosenPeak && t.frames ≤ selected.depth)
            s!"conditional underestimate for {c}, {w}, {n}, {space}"
          maxNeed := max maxNeed t.need
          maxPeak := max maxPeak extra
          trials := trials + 1
      -- In this grid the first refusal can preclude a *copying* retry
      -- even when the marker still fits in the existing allocation.
      ensure ((maxNeed < chosenGrant) == (2 ≤ w && w ≤ c))
        s!"unexpected slack at capacity {c}, width {w}: {maxNeed} vs {chosenGrant}"
      if maxNeed == grant then grantTight := grantTight + 1
      if maxPeak == peak then peakTight := peakTight + 1
      if maxNeed == chosenGrant then splitGrantTight := splitGrantTight + 1
      if maxPeak == chosenPeak then splitPeakTight := splitPeakTight + 1
      if c == 1 && w == 4 then
        ensure (maxNeed == 18 && maxPeak == 5) "missing tight witnesses for retry"
  ensure (trials == 3711 && grantTight == 48 && peakTight == 70) "retry sweep changed"
  IO.println s!"Ownership flow: {trials} executions, tight grants {grantTight} → {splitGrantTight}/77, tight peaks {peakTight} → {splitPeakTight}/77."
  ensure (splitGrantTight == 62 && splitPeakTight == 77) "conditional precision changed"

private def routing : IO Unit := do
  let p ← loadPool "examples/library/ticket-routing.v"
  let table ← get (Borrow.link p)
  let ⟨f, args⟩ ← get (Linear.resolve table.owners "routeAndWrite" [5,2,7])
  let price := f.flow.summary
  ensure (price.grant.eval 1 args == 24 && price.peak.eval 1 args == 6 && price.depth == 3)
    "relabel and identity must preserve the original choice"
  let report := String.intercalate "\n" table.summaries
  for fragment in ["on Attempt.Refused grant at_most max(capacity + n + 3, 5) extra_cells at_most 0 frames 1 net_debit at_most 5 growth at_most 0",
      "from Route.UseTicket grant at_most 4 extra_cells at_most 0",
      "on Route.UseFallback grant at_most max(capacity + width + 4, 8) extra_cells at_most 0"] do
    ensure (report.contains fragment) s!"missing {fragment}"
  ensure (!(report.contains "Ticket.Run")) "private constructor escaped into the interface"
  ensure (report.contains "when fallback == width grant at_most max(capacity + width + 15, 18)")
    "identical requests cannot succeed on retry"
  let unguarded := { p with owners := p.owners.map fun fn =>
    { fn with hints := fn.hints.map fun h => { h with guard := none } } }
  let .error msg := Borrow.link unguarded
    | throw (IO.userError "a conditional grant was accepted on all inputs")
  ensure (msg.contains "routeAndWrite: all inputs: grant: cannot prove") msg

/-- A shallow input can enter a function with a deeper alternative. The
    same pool must fail when one extra slot enables the deeper call. -/
private def entry : IO Unit := do
  let p ← loadPool "examples/tickets.v"
  let p := { p with frames := 1, cells := 1, body := [
    .draw 20, .array "a", .bindOwner "t" "begin" "a" [.lit 1],
    .bindOwner "a" "record" "t" [.lit 7], .drop "a"] }
  let _ ← get (Pool.check [] p)
  let .error msg := Pool.check [] { p with cells := 2 }
    | throw (IO.userError "ready input escaped frame check")
  ensure (msg.contains "needs 2 frames") msg
  let _ ← get (Pool.check [] { p with cells := 2, frames := 2 })

/-- An ordinary user-defined sum, with no allocator instructions. The
    outer wrapper hides the choice, and the expensive call sits behind the
    third alternative. Only the local route reaches the combined entry. -/
private def nested : IO Unit := do
  let (_, p) ← get (parsePool "
    pool steps 10 cells 1 slots 0 frames 2 {
      exits Delivery { Local(array); Relay(array); Remote(array); }
      linear Envelope { Wrapped(Delivery); }
      own fn packLocal(array) returns Envelope {
        wrap Delivery.Local;
        wrap Envelope.Wrapped;
      }
      own fn forward(Envelope) returns Envelope {}
      own fn hop(array) returns array {}
      own fn deliver(Envelope) returns array {
        match { Wrapped {
          match { Remote { call hop(); call hop(); } Relay { call hop(); } Local {} }
        } }
      }
      own fn deliverLocal(array) returns array {
        call packLocal();
        call forward();
        call deliver();
      }
      draw 10;
      array a;
      let a = call deliverLocal(a);
      drop a;
    }")
  let report ← get (Pool.check [] p)
  ensure (report.contains "deliverLocal(array) returns array grant at_most 8 extra_cells at_most 0 frames 2")
    "freshly introduced tags must survive nested wrappers and calls"
  ensure (report.contains "deliver(Envelope) returns array grant at_most 5 extra_cells at_most 0 frames 2")
    "unrestricted delivery must still account for the remote alternative"
  let .error msg := Pool.check [] { p with frames := 1 }
    | throw (IO.userError "local path incorrectly dropped a frame")
  ensure (msg.contains "needs 2 frames") msg

/-- A shared call graph can represent exponentially many operations.
    Widening must retain unconditional output information without
    replaying the expanded sequence at the next composition. -/
private def repeated : IO Unit := do
  let mut p := Linear.Path.emit [false]
  for _ in [:128] do
    let some next := p.seq p | throw (IO.userError "lost a feasible path")
    p := next
  let some (.tag false _) := p.run .hole
    | throw (IO.userError "lost a known constructor under widening")
  ensure (p.seq (Linear.Path.same.enter true)).isNone "admitted an incompatible continuation"
  ensure (p.seq (Linear.Path.same.enter false)).isSome "lost the compatible continuation"

def run : IO Unit := do
  repeated
  retry
  routing
  entry
  nested

end Workloads.Flow
