import V.PipeRecovery

namespace V.Pipe

/-- Only a positive acceptance advances the output cursor. -/
structure Pending where
  bytes : ByteArray
  cursor : Nat
  live : cursor < bytes.size
  more : Bool

def Pending.accept (p : Pending) (limit : Nat) (positive : 0 < limit) :
    {stop : Nat // p.cursor < stop ∧ stop ≤ p.bytes.size ∧
      stop - p.cursor = min limit (p.bytes.size - p.cursor)} :=
  ⟨min (p.cursor + limit) p.bytes.size, by have := p.live; omega⟩

/-- An accepted slice followed by the pending suffix reconstructs the
    exact pre-write bytes, independently of which sink accepts each part. -/
theorem Pending.partition (p : Pending) (limit : Nat) (positive : 0 < limit) :
    let stop := (p.accept limit positive).val
    let out := p.bytes.extract p.cursor stop
    out.size = min limit (p.bytes.size - p.cursor) ∧
      out ++ p.bytes.extract stop p.bytes.size = p.bytes.extract p.cursor p.bytes.size := by
  have ⟨next, fits, count⟩ := (p.accept limit positive).property
  simp only [ByteArray.size_extract, Nat.min_eq_left fits, count,
    ByteArray.extract_append_extract, Nat.min_eq_left (Nat.le_of_lt next), Nat.max_eq_right fits,
    and_self]

structure Meter where
  read : Nat := 0
  written : Nat := 0
  alternate : Nat := 0
  recoveries : Nat := 0
  redirected : Nat := 0
  rejected : Nat := 0
  waits : Nat := 0
  attempts : Nat := 0
  resumed : Nat := 0
  cancelled : Nat := 0
  peakHeld : Nat := 0
  needed : Nat := 0
  spent : Nat := 0
  returned : Nat := 0
  held : Nat := 0
  balanced : needed = held + spent + returned := by rfl
  funding : Owned.Credit := ⟨0, 0⟩
  settled : funding.need = held + spent + funding.give := by rfl

/-- A policy runs on the sink pair alone. The sibling's outstanding
    obligations stay live and cannot contribute to the policy's grant. -/
def Meter.settle (m : Meter) (t : Transfer) (sibling : Nat := 0) : Except String Meter := do
  if h : m.held = t.before + sibling then
    return { m with
      needed := m.needed + t.need
      spent := m.spent + t.spent
      returned := m.returned + t.returned
      held := t.result.held + sibling
      peakHeld := max m.peakHeld (t.result.held + sibling)
      balanced := by have := m.balanced; have := t.balance; omega
      funding := m.funding.seq t.credit
      settled := by
        have := m.settled
        have := t.balance
        have eq := m.funding.seq_balance t.credit
        change (m.funding.seq t.credit).need + m.funding.give + t.returned =
          m.funding.need + t.need + (m.funding.seq t.credit).give at eq
        omega }
  throw "unbalanced pipe transfer"

/-- First install a returned owner, then validate its public output.
    An invalid byte or failed transport still has a cancellation path. -/
inductive Phase where
  | reading
  | returned (tag : String)
  | prepare (more : Bool)
  | writing (pending : Pending)
  | resuming
  | stopped (more : Bool)
  | closed

def Phase.suspended : Phase → Bool
  | .prepare more | .stopped more => more
  | .writing p => p.more
  | .resuming => true
  | _ => false

structure Session where
  state : Owner
  final : Bool := false
  phase : Phase := .reading
  meter : Meter := {}
  routes : Option Routes := none

def Session.alternate (s : Session) := s.routes.any Routes.alternate

def Plan.startSession (p : Plan) : Session :=
  { state := p.start, routes := p.handler.recovery.map fun _ => Routes.start }

inductive Reply where
  | byte (value : UInt8)
  | eof
  | accept (limit : Nat)
  | wait
  | failure

private def nextPhase (final : Bool) : Phase := if final then .closed else .reading

/-- Commit the returned owner and its receipt before interpreting the reply.
    A finished resume consumes the old suspension, even on protocol errors. -/
private def install (s : Session) (m : Meter) (final : Bool) (t : Transfer) :
    Except String Session := do
  let m ← m.settle t
  let (tag, state) ← t.exit
  let phase := if tag == "More" then Phase.prepare true else .returned tag
  return {s with state, final, phase, meter := m}

def validate (l : Limits) (s : Session) (tag : String) : Except String Session := do
  unless valid l.width s.state do throw "pipe handler changed buffer shape"
  match tag with
  | "Read" =>
    if s.final then throw "Read after EOF"
    return {s with phase := .reading}
  | "Reject" => return {s with phase := nextPhase s.final, meter.rejected := s.meter.rejected + 1}
  | "End" => return {s with phase := .closed}
  | "Write" => return {s with phase := .prepare false}
  | _ => throw s!"unknown pipe exit '{tag}'"

def prepare (l : Limits) (s : Session) (more : Bool) : Except String Session := do
  let bytes ← output l.width s.state
  if h : 0 < bytes.size then
    return {s with phase := .writing ⟨bytes, 0, h, more⟩}
  if more then throw "More requires a nonempty write"
  return {s with phase := nextPhase s.final}

def resume (p : Plan) (l : Limits) (s : Session) : Except String Session := do
  let some c := p.handler.continuation | throw "missing pipe continuation"
  let t ← c.resume.call l s.state #v[] p.cells
  install s {s.meter with resumed := s.meter.resumed + 1} s.final t

def cancel (p : Plan) (l : Limits) (s : Session) : Except String Session := do
  let some c := p.handler.continuation | throw "missing pipe cancellation"
  let t ← c.cancel.call l s.state #v[] p.cells
  let m ← s.meter.settle t
  return {s with state := t.result, phase := .closed, meter := {m with cancelled := m.cancelled + 1}}

/-- A successful retry leaves the entire pending request in place, including
    the confirmed cursor, even when the destination changes. -/
def Session.route (s : Session) (d : Decision) (m : Meter) (more : Bool) : Session :=
  {s with
    routes := some d.routes
    phase := if d.retry then s.phase else .stopped more
    meter := {m with
      recoveries := m.recoveries + 1
      redirected := m.redirected + if d.retry && s.alternate != d.routes.alternate then 1 else 0}}

theorem Session.retry_preserves (s : Session) (d : Decision) (m : Meter) (p : Pending)
    (writing : s.phase = .writing p) (retry : d.retry = true) :
    (s.route d m p.more).phase = .writing p ∧ (s.route d m p.more).state = s.state ∧
    (s.route d m p.more).final = s.final := by
  simp [route, retry, writing]

/-- One transport attempt. Partial acceptance and waits retain the original
    owner. Resume is a separate step after the final slice has been flushed. -/
def advance (plan : Plan) (l : Limits) (s : Session) (reply : Reply) :
    Except String (Session × ByteArray) := do
  let m := {s.meter with attempts := s.meter.attempts + 1}
  let receive := fun (event : Fin 257) (m : Meter) => do
    let t ← plan.handler.input.call l s.state (argument event) plan.cells
    return (← install s m (event.val == 256) t, ByteArray.empty)
  match s.phase, reply with
  | .closed, _ | .returned _, _ | .resuming, _ | .prepare _, _ | .stopped _, _ =>
    throw "pipe is not polling"
  | _, .wait =>
    return ({s with meter := {m with waits := m.waits + 1}}, ByteArray.empty)
  | .writing p, .failure =>
    let some policy := plan.handler.recovery
      | throw s!"transport error on attempt {m.attempts} after {m.written} output bytes"
    let some routes := s.routes | throw "missing sink pair"
    let d ← recover policy l routes p.cursor (p.bytes.size - p.cursor)
    let paid ← m.settle d.receipt s.state.held
    return (s.route d paid p.more, ByteArray.empty)
  | .reading, .failure => throw s!"transport error on attempt {m.attempts} after {m.written} output bytes"
  | .reading, .byte b =>
    let event : Fin 257 := ⟨b.toNat, by have := b.toNat_lt; omega⟩
    receive event {m with read := m.read + 1}
  | .reading, .eof => receive 256 m
  | .reading, .accept _ => throw "no pending output"
  | .writing p, .accept limit =>
    if h : 0 < limit then
      let stop := (p.accept limit h).val
      let phase := if more : stop < p.bytes.size then
          Phase.writing {p with cursor := stop, live := more}
        else if p.more then Phase.resuming else nextPhase s.final
      let out := p.bytes.extract p.cursor stop
      let meter := {m with
        written := m.written + out.size
        alternate := m.alternate + if s.alternate then out.size else 0}
      return ({s with phase, meter}, out)
    else throw "write allowance must be positive, use wait for backpressure"
  | .writing _, _ => throw "drain pending output before reading"

end V.Pipe
