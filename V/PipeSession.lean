import V.Pipe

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

structure Meter where
  read : Nat := 0
  written : Nat := 0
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

def Meter.settle (m : Meter) (t : Transfer) : Except String Meter := do
  if h : m.held = t.before then
    return { m with
      needed := m.needed + t.need
      spent := m.spent + t.spent
      returned := m.returned + t.returned
      held := t.result.held
      peakHeld := max m.peakHeld t.result.held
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
  | prepare (more : Bool)
  | writing (pending : Pending)
  | resuming
  | closed

def Phase.suspended : Phase → Bool
  | .prepare more => more
  | .writing p => p.more
  | .resuming => true
  | _ => false

structure Session where
  state : Owner
  final : Bool := false
  phase : Phase := .reading
  meter : Meter := {}

inductive Reply where
  | byte (value : UInt8)
  | eof
  | accept (limit : Nat)
  | wait
  | failure

private def nextPhase (final : Bool) : Phase := if final then .closed else .reading

private def install (l : Limits) (m : Meter) (final : Bool) (t : Transfer) :
    Except String Session := do
  let m ← m.settle t
  let (tag, state) ← t.exit
  if tag == "More" then return ⟨state, final, .prepare true, m⟩
  unless valid l.width state do throw "pipe handler changed buffer shape"
  match tag with
  | "Read" =>
    if final then throw "Read after EOF"
    return ⟨state, false, .reading, m⟩
  | "Reject" => return ⟨state, final, nextPhase final, {m with rejected := m.rejected + 1}⟩
  | "End" => return ⟨state, final, .closed, m⟩
  | "Write" => return ⟨state, final, .prepare false, m⟩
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
  install l {s.meter with resumed := s.meter.resumed + 1} s.final t

def cancel (p : Plan) (l : Limits) (s : Session) : Except String Meter := do
  let some c := p.handler.continuation | throw "missing pipe cancellation"
  let t ← c.cancel.call l s.state #v[] p.cells
  let m ← s.meter.settle t
  unless valid l.width t.result && m.held == 0 do throw "cancellation failed to restore pipe buffers"
  return {m with cancelled := m.cancelled + 1}

/-- One transport attempt. Partial acceptance and waits retain the original
    owner. Resume is a separate step after the final slice has been flushed. -/
def advance (plan : Plan) (l : Limits) (s : Session) (reply : Reply) :
    Except String (Session × ByteArray) := do
  let m := {s.meter with attempts := s.meter.attempts + 1}
  let receive := fun (event : Fin 257) (m : Meter) => do
    let t ← plan.handler.input.call l s.state (argument event) plan.cells
    return (← install l m (event.val == 256) t, ByteArray.empty)
  match s.phase, reply with
  | .closed, _ | .resuming, _ | .prepare _, _ => throw "pipe is not polling"
  | _, .wait =>
    return ({s with meter := {m with waits := m.waits + 1}}, ByteArray.empty)
  | _, .failure => throw s!"transport error on attempt {m.attempts} after {m.written} output bytes"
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
      return ({s with phase, meter := {m with written := m.written + out.size}}, out)
    else throw "write allowance must be positive, use wait for backpressure"
  | .writing _, _ => throw "drain pending output before reading"

end V.Pipe
