import V.ArrayRoutine
import V.WordTime

namespace V.Borrow
open Linear

/-- A frame builder carries the per-slot upper bounds used to transport
    a word-dependent estimate through argument and local initialization. -/
structure Frame (k j : Nat) where
  cost : Nat
  timed : Vector Word k → Timed (Vector Word j) cost
  bounds : Vector (Linear.Operand k) j
  valid : ∀ args, Linear.WordsLE (timed args).val (bounds.map (Linear.Operand.read args))

def Frame.run (input : Frame k j) (args : Vector Word k) := (input.timed args).val

private def Frame.charge (input : Frame k j) (dispatch result : Nat) : Frame k j where
  cost := dispatch + (input.cost + result)
  timed args :=
    let words := (input.timed args).add result
    ⟨words.val, dispatch + words.spent, Nat.add_le_add_left words.paid dispatch⟩
  bounds := input.bounds
  valid := input.valid

/-- Prepare the local words before entering a tail, preserving its storage effect. -/
def Tail.init {j k : Nat} {room r : Bool} (input : Frame k j)
    (callee : Tail j room r) (frames : Nat := 0) : Tail k room r where
  bound := .add (.lit input.cost) callee.bound
  depth := frames + callee.depth
  run b args spare :=
    let frame := input.timed args
    let out := callee.run b frame.val spare
    ⟨out.result, out.after, frame.spent + out.work, Nat.add_le_add frame.paid out.paid,
      out.capacity, out.length, ⟨frames + out.peak.val, by have := out.peak.isLt; omega⟩⟩
  wordBound := callee.wordBound.map fun v =>
    ⟨(Time.const input.cost).add (v.val.pass input.bounds), fun b args h => by
      simp only [Time.eval_add, Time.eval_const, Time.eval_pass]
      exact Nat.add_le_add (input.timed args).paid (Nat.le_trans (v.property b (input.run args) h)
        (v.val.monoWords _ (input.valid args)))⟩

/-- Local initialization charges for preparing the words on either exit path. -/
def Program.init {j k : Nat} {r : Bool} (cost : Nat)
    (prepare : Vector Word k → Timed (Vector Word j) cost) (callee : Program j r) : Program k r where
  bound := .add (.lit cost) callee.bound
  spareBound := .add (.lit cost) callee.spareBound
  depth := callee.depth
  run b args space :=
    let frame := prepare args
    let out := callee.run b frame.val space
    ⟨out.result, out.after, frame.spent + out.work, out.scratch, Nat.add_le_add frame.paid out.paid,
      out.fits, out.storage, out.length, out.unchanged, out.peak⟩
  sparePaid b args space room :=
    Nat.add_le_add (prepare args).paid (callee.sparePaid b (prepare args).val space room)
  spare b args space room := callee.spare b (prepare args).val space room

def Routine.init {j k : Nat} {r : Bool} (input : Frame k j) (callee : Routine j r) : Routine k r :=
  match callee with
  | .fixed p => .fixed (p.init input)
  | .growing p => .growing (p.init input.cost input.timed)

/-- A forwarded call installs a fresh frame. Fixed helpers retain the
    argument-sensitive estimate and growing ones retain the spare-slot rule. -/
def Routine.forwardFrame {j k : Nat} {r : Bool} (callee : Routine j r) (input : Frame k j)
    (dispatch : Nat) : Routine k r :=
  match callee with
  | .fixed p => .fixed (p.init (input.charge dispatch r.toNat) dispatch)
  | .growing p => .growing (p.forwardTimed (input.cost + r.toNat) (fun args => (input.timed args).add r.toNat) dispatch)

end V.Borrow
