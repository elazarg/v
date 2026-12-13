import V.ArrayRoutine

namespace V.Borrow

/-- Prepare the local words before entering a tail, preserving its storage effect. -/
def Tail.init {j k : Nat} {room r : Bool} (cost : Nat)
    (prepare : Vector Word k → Vector Word j) (callee : Tail j room r) : Tail k room r where
  bound := .add (.lit cost) callee.bound
  depth := callee.depth
  run b args spare :=
    let out := callee.run b (prepare args) spare
    ⟨out.result, out.after, cost + out.work, Nat.add_le_add_left out.paid cost,
      out.capacity, out.length, out.peak⟩

/-- Local initialization charges for preparing the words on either exit path. -/
def Program.init {j k : Nat} {r : Bool} (cost : Nat)
    (prepare : Vector Word k → Vector Word j) (callee : Program j r) : Program k r where
  bound := .add (.lit cost) callee.bound
  spareBound := .add (.lit cost) callee.spareBound
  depth := callee.depth
  run b args space :=
    let out := callee.run b (prepare args) space
    ⟨out.result, out.after, cost + out.work, out.scratch, Nat.add_le_add_left out.paid cost,
      out.fits, out.length, out.unchanged, out.peak⟩
  sparePaid b args space room := Nat.add_le_add_left (callee.sparePaid b (prepare args) space room) cost
  spare b args space room := callee.spare b (prepare args) space room

def Routine.init {j k : Nat} {r : Bool} (cost : Nat)
    (prepare : Vector Word k → Vector Word j) (callee : Routine j r) : Routine k r :=
  match callee with
  | .fixed p => .fixed (p.init cost prepare)
  | .growing p => .growing (p.init cost prepare)

end V.Borrow
