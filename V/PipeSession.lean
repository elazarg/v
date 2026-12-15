import V.Pipe

namespace V.Pipe

/-- An output request owns the unsent suffix. Only a positive acceptance
    advances its cursor. A blocked write leaves this exact request live. -/
structure Pending where
  bytes : ByteArray
  cursor : Nat
  live : cursor < bytes.size
  final : Bool

inductive Phase where
  | reading
  | writing (pending : Pending)
  | closed

def nextPhase (final : Bool) : Phase := if final then .closed else .reading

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
  needed : Nat := 0
  spent : Nat := 0
  returned : Nat := 0
  balanced : needed = spent + returned := by rfl

def Meter.settle (m : Meter) (t : Turn width) : Meter :=
  { m with
    needed := m.needed + t.need
    spent := m.spent + t.spent
    returned := m.returned + t.returned
    balanced := by have := m.balanced; have := t.balance; omega }

structure Session (width : Nat) where
  state : buffers.El
  valid : fixed width state
  phase : Phase := .reading
  meter : Meter := {}

def start (width : Nat) : Session width :=
  { state := initial width, valid := initial_fixed width }

inductive Reply where
  | byte (value : UInt8)
  | eof
  | accept (limit : Nat)
  | wait
  | failure

private def receive (handler : Handler) (l : Limits) (x : buffers.El)
    (m : Meter) (event : Fin 257) : Except String (Session l.width) := do
  let t ← step handler l x event
  let m := m.settle t
  let final := event.val == 256
  match t.action with
  | .read => return ⟨t.state, t.valid, .reading, m⟩
  | .reject => return ⟨t.state, t.valid, nextPhase final, {m with rejected := m.rejected + 1}⟩
  | .end => return ⟨t.state, t.valid, .closed, m⟩
  | .write bytes =>
    if h : 0 < bytes.size then
      return ⟨t.state, t.valid, .writing ⟨bytes, 0, h, final⟩, m⟩
    else return ⟨t.state, t.valid, nextPhase final, m⟩

/-- One host attempt. A byte or EOF funds one V call. Transport waits and
    partial accepts do not run the handler again or release its buffers.
    The returned slice is the only output to commit for this transition. -/
def advance (handler : Handler) (l : Limits) (s : Session l.width) (reply : Reply) :
    Except String (Session l.width × ByteArray) := do
  let m := {s.meter with attempts := s.meter.attempts + 1}
  match s.phase, reply with
  | .closed, _ => throw "event after pipe closed"
  | _, .wait =>
    return ({s with meter := {m with waits := m.waits + 1}}, ByteArray.empty)
  | _, .failure => throw s!"transport error on attempt {m.attempts} after {m.written} output bytes"
  | .reading, .byte b =>
    let event : Fin 257 := ⟨b.toNat, by have := b.toNat_lt; omega⟩
    return (← receive handler l s.state {m with read := m.read + 1} event, ByteArray.empty)
  | .reading, .eof => return (← receive handler l s.state m 256, ByteArray.empty)
  | .reading, .accept _ => throw "no pending output"
  | .writing p, .accept limit =>
    if h : 0 < limit then
      let stop := (p.accept limit h).val
      let phase := if more : stop < p.bytes.size then
          Phase.writing {p with cursor := stop, live := more}
        else nextPhase p.final
      let out := p.bytes.extract p.cursor stop
      return (⟨s.state, s.valid, phase, {m with written := m.written + out.size}⟩, out)
    else throw "write allowance must be positive, use wait for backpressure"
  | .writing _, _ => throw "drain pending output before reading"

end V.Pipe
