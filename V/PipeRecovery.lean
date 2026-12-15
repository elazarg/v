import V.Pipe

namespace V.Pipe
open Linear

/-- Sink identities belong to this driver. The active position in the
    returned pair selects the output, including after the pending write. -/
structure Routes where
  pair : Sink × Sink
  valid : pair = (⟨0⟩, ⟨1⟩) ∨ pair = (⟨1⟩, ⟨0⟩)

def Routes.start : Routes := ⟨(⟨0⟩, ⟨1⟩), .inl rfl⟩

def Routes.alternate (routes : Routes) := routes.pair.1.key == 1

private def Routes.receive (owner : Owner) : Except String Routes := do
  if same : owner.port = sinks then
    let pair : Sink × Sink := (show sinks.El from same ▸ owner.value)
    if h : pair = (⟨0⟩, ⟨1⟩) ∨ pair = (⟨1⟩, ⟨0⟩) then return ⟨pair, h⟩
    throw "recovery did not return both original sinks"
  throw "recovery must return the pair of sinks"

structure Decision where
  receipt : Transfer
  routes : Routes
  retry : Bool

/-- A confirmed zero-byte failure is the only time the host lends out its
    routes. No data cursor is returned by the policy. -/
def recover (policy : Entry 2) (limits : Limits) (routes : Routes) (sent remaining : Nat) :
    Except String Decision := do
  unless sent + remaining ≤ limits.width do throw "pending write exceeds pipe width"
  let r ← policy.call limits ⟨sinks, routes.pair⟩ (← recoveryArgs sent remaining) 2
  let (tag, owner) ← r.exit
  return ⟨r, ← Routes.receive owner, tag == "Retry"⟩

end V.Pipe
