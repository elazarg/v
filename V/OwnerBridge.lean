import V.Owned
import V.ArrayChecker

namespace V.Owned

/-- Independent of the abstract loan size. Peak counts the additional live
    cells above the entry allocation, including overlap on resize. -/
structure Observation where
  refused : Bool
  words : Array Word
  capacity : Nat
  work : Nat
  peak : Nat
  frames : Nat

def appendOne (b : Buffer) (x : Word) (space : Nat) : Observation :=
  let openResult := (reserve 1).run b space
  let closed := ((reserve 1).seq (resolve x)).run b space
  ⟨openResult.out.isRight, closed.out.data, closed.out.capacity, closed.work,
    closed.peak, closed.frames⟩

def observe {b : Buffer} {space budget depth : Nat}
    (o : Borrow.Outcome b space budget depth false) : Observation :=
  ⟨o.full, o.after.data, o.after.capacity, o.work,
    o.after.capacity + o.scratch - b.capacity, o.peak.val⟩

/-- The existing reserve / push / explicit return implementation agrees
    with the two-stage library on all three paths, for every input. -/
theorem append_refines {k : Nat} (i : Fin k) (args : Vector Word k) (b : Buffer)
    (space : Nat) :
    observe ((Borrow.Program.reserve (.push (fun xs => .full xs[i] 1) (.exit .bare))).run b args space) =
      appendOne b args[i] space := by
  have full := b.fits
  dsimp only [appendOne, Action.seq, Receipt.seq]
  generalize ho : (reserve 1).run b space = start
  dsimp only [reserve] at ho
  split at ho
  · rename_i spare
    have free : b.data.size < b.capacity := spare
    subst start
    simp [observe, Borrow.Program.reserve, Borrow.Outcome.full, Borrow.Completion.isFull,
      Borrow.Tail.push, Timed.full, Borrow.Tail.exit, Borrow.Exit.bare, resolve, Action.branch, finish, cells, free]
  · rename_i spare
    have free : ¬ b.data.size < b.capacity := spare
    have cap : max (b.data.size + 1) (2 * b.capacity) = max 1 (2 * b.capacity) := by omega
    split at ho
    · rename_i fits
      rw [cap] at fits
      subst start
      simp [observe, Borrow.Program.reserve, Borrow.Outcome.full, Borrow.Completion.isFull,
        Borrow.Tail.push, Timed.full, Borrow.Tail.exit, Borrow.Exit.bare, resolve, Action.branch, finish, cells, free, fits,
        cap] <;> omega
    · rename_i fits
      rw [cap] at fits
      subst start
      simp [observe, Borrow.Program.reserve, Borrow.Outcome.full, Borrow.Completion.isFull,
        resolve, Action.branch, Action.skip, cells, free, fits]

/-- For any fallible callee, removing the nested dispatch changes one
    charge and one frame. The callee still receives the same storage. -/
theorem forward_equivalent {j k : Nat} {r : Bool} (f : Borrow.Program j r)
    (cost : Nat) (args : Vector Word k) (pass : Vector Word k → Vector Word j)
    (b : Buffer) (space : Nat) :
    let direct := (f.forward cost pass 1).run b args space
    let inline := (f.forward cost pass 0).run b args space
    direct.after = inline.after ∧ direct.result = inline.result ∧
      direct.scratch = inline.scratch ∧ direct.work = inline.work + 1 ∧
      direct.peak.val = inline.peak.val + 1 := by
  simp [Borrow.Program.forward, Borrow.Program.forwardTimed, Timed.full, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

open V.Borrow

def appendDecl : ArrayFn := {
  name := "append", array := "b", inputs := [], params := ["x"], budget := none,
  body := [.reserve "b", .push "b" (.var "x"), .ret none] }

/- A concrete syntax tree passes the real array compiler. All successful
    and refused calls obey the independent reservation semantics. -/
set_option maxHeartbeats 400000 in
theorem compile_append : ∃ p, compile appendDecl = .ok p ∧
    ∀ b args space, Owned.observe (p.run b args space) =
      Owned.appendOne b (args.get ⟨0, by decide⟩) space := by
  refine ⟨_, rfl, ?_⟩
  intro b args space
  refine Eq.trans ?_ (Owned.append_refines ⟨0, by decide⟩ args b space)
  change Owned.observe (((Program.reserve (.push (fun xs => .full xs[0] 1) (.exit .bare))).init 0 (fun xs : Vector Word 1 => .full xs 0)).run b args space) = _
  simp only [Owned.observe, Program.init, Outcome.full, Timed.full, Nat.zero_add]
  rfl

end V.Owned
