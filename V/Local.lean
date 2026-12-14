import V.ArrayRoutine

namespace V.Borrow
open Linear

/-- A frame builder carries the per-slot upper bounds used to transport
    a word-dependent estimate through argument and local initialization. -/
structure Frame (k j : Nat) where
  cost : Nat
  run : Vector Word k → Vector Word j
  bounds : Vector (Linear.Operand k) j
  valid : ∀ args, Linear.WordsLE (run args) (bounds.map (Linear.Operand.read args))

/-- Prepare the local words before entering a tail, preserving its storage effect. -/
def Tail.init {j k : Nat} {room r : Bool} (input : Frame k j)
    (callee : Tail j room r) (frames : Nat := 0) : Tail k room r where
  bound := .add (.lit input.cost) callee.bound
  depth := frames + callee.depth
  run b args spare :=
    let out := callee.run b (input.run args) spare
    ⟨out.result, out.after, input.cost + out.work, Nat.add_le_add_left out.paid input.cost,
      out.capacity, out.length, ⟨frames + out.peak.val, by have := out.peak.isLt; omega⟩⟩
  wordBound := callee.wordBound.map fun v =>
    ⟨(Time.const input.cost).add (v.val.pass input.bounds), fun b args h => by
      simp only [Time.eval_add, Time.eval_const, Time.eval_pass]
      exact Nat.add_le_add_left (Nat.le_trans (v.property b (input.run args) h)
        (v.val.monoWords _ (input.valid args))) input.cost⟩

/-- Local initialization charges for preparing the words on either exit path. -/
def Program.init {j k : Nat} {r : Bool} (cost : Nat)
    (prepare : Vector Word k → Vector Word j) (callee : Program j r) : Program k r where
  bound := .add (.lit cost) callee.bound
  spareBound := .add (.lit cost) callee.spareBound
  depth := callee.depth
  run b args space :=
    let out := callee.run b (prepare args) space
    ⟨out.result, out.after, cost + out.work, out.scratch, Nat.add_le_add_left out.paid cost,
      out.fits, out.storage, out.length, out.unchanged, out.peak⟩
  sparePaid b args space room := Nat.add_le_add_left (callee.sparePaid b (prepare args) space room) cost
  spare b args space room := callee.spare b (prepare args) space room

def Routine.init {j k : Nat} {r : Bool} (input : Frame k j) (callee : Routine j r) : Routine k r :=
  match callee with
  | .fixed p => .fixed (p.init input)
  | .growing p => .growing (p.init input.cost input.run)

/-- A forwarded call installs a fresh frame. Fixed helpers retain the
    argument-sensitive estimate and growing ones retain the spare-slot rule. -/
def Routine.forwardFrame {j k : Nat} {r : Bool} (callee : Routine j r) (input : Frame k j)
    (dispatch : Nat) : Routine k r :=
  match callee with
  | .fixed p => .fixed (p.init {input with cost := dispatch + (input.cost + r.toNat)} dispatch)
  | .growing p => .growing (p.forward (input.cost + r.toNat) input.run dispatch)

end V.Borrow
