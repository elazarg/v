import V.IndexPath
import V.ArrayFrame

namespace V.Borrow

/-- A fixed call can write at most its result slot in the caller. -/
def Tail.Destination.target : Tail.Destination k r → Option (Fin k)
  | .discard => none
  | .into i => some i

theorem Tail.Destination.preserves (d : Tail.Destination k r) (result : Result r)
    (args : Vector Word k) (i : Fin k) (h : d.target ≠ some i) :
    (d.store result args)[i] = args[i] := by
  cases d with
  | discard => cases result; rfl
  | into j =>
    have ne : j.val ≠ i.val := fun e => h (congrArg some (Fin.ext e))
    cases result
    simp [store, ne]

def Table.target (table : Table) (name : String) : Except String Function := do
  let some g := table.functions.find? (·.decl.name == name)
    | throw s!"unknown array function '{name}' (calls require an earlier declaration)"
  return g

def callDestination (f : ArrayFn) (name : String) :
    (r : Bool) → Option String → Except String (Tail.Destination f.params.length r)
  | false, none => .ok .discard
  | true, some dest => do return .into (← wordIndex f dest)
  | true, none => .error s!"'{name}' returns a word, bind it with 'into'"
  | false, some _ => .error s!"'{name}' does not return a word"

/-- Calls in a fixed edit use the ordinary word scope. Checked positions
    are absent from it and the only mutable loan is the destination. -/
def compileFixedCall (fs : Table) (f : ArrayFn) (name array : String)
    (args : List Expr) (dest : Option String) : Except String (Tail.FixedCall f.params.length) := do
  if f.inputs.contains array then throw s!"cannot write read-only input '{array}'"
  checkArray f array
  let g ← fs.target name
  let input ← prepareCall f g.decl args
  let .fixed callee := g.impl
    | throw s!"'{name}' may grow or fail, delegate before any edits or use 'try call ... else return' before edits to continue"
  let bind ← callDestination f name g.decl.returnsWord dest
  return ⟨callee, bind, input.cost, input.timed, fs.dispatch⟩

namespace Indexed

variable {k n : Nat} {m : List Domain}

/-- Reassemble the loan with its actual spare capacity. The helper gets
    no permission to append. Its receipt puts its result back at exactly
    the length that justified all positions in the caller. -/
def State.buffer (s : State k n) (spare : Nat) : Buffer :=
  ⟨s.data.toArray, n + spare, by simp⟩

def Scan.call (c : Tail.FixedCall k) : Scan k where
  cost := c.bound
  depth := c.depth
  run ctx s :=
    let sub := c.run (s.buffer ctx.spare) s.vars
    let data := sub.after.data.toVector.cast (sub.length.trans s.data.size_toArray)
    ⟨⟨data, sub.vars⟩, sub.work, sub.peak⟩
  paid {n} ctx s := by
    have h := (c.run (s.buffer ctx.spare) s.vars).paid
    rw [show (s.buffer ctx.spare).data.size = n from s.data.size_toArray] at h
    exact Nat.le_trans h (Cost.eval_mono _ (Nat.le_add_right ..))

/-- Both uniform and amortized visits resume in the original scope.
    The price proof changes, while the call and continuation stay the same. -/
def Path.withCall {α : Type} [Price α] (c : Tail.FixedCall k) (rest : Path bounded k m α)
    (bound : α) (paid : ∀ size, c.bound.eval size + Price.eval rest.cost size ≤ Price.eval bound size) :
    Path bounded k m α :=
  ⟨bound, max c.depth rest.depth, fun {n} ctx s =>
    let entry : Scope bounded [] n := ⟨ctx.base, fun i => Fin.elim0 i, ctx.spare⟩
    let sub := (Scan.call c).run entry s
    let out := rest.run ctx sub.state
    ⟨{ out.val with work := sub.work + out.val.work },
     Nat.le_trans (Nat.add_le_add ((Scan.call c).paid entry s) out.property) (paid _),
     maxPeak sub.peak out.peak⟩⟩

def Path.call (c : Tail.FixedCall k) (rest : Path bounded k m Cost) : Path bounded k m Cost :=
  withCall c rest (.add c.bound rest.cost) (fun _ => Nat.le_refl _)

def Path.constantCall (c : Tail.FixedCall k) (cap : Nat) (paid : ∀ n, c.bound.eval n ≤ cap)
    (rest : Path bounded k m Nat) : Path bounded k m Nat :=
  withCall c rest (cap + rest.cost) (fun n => Nat.add_le_add_right (paid n) _)

theorem Path.call_rejoin (c : Tail.FixedCall k) (rest : Path bounded k m Cost)
    (ctx : Scope bounded m n) (s : State k n) :
    let sub := c.run (s.buffer ctx.spare) s.vars
    let data := sub.after.data.toVector.cast (sub.length.trans s.data.size_toArray)
    let out := rest.run ctx ⟨data, sub.vars⟩
    let actual := (Path.call c rest).run ctx s
    actual.val = { out.val with work := sub.work + out.val.work } ∧
      actual.peak.val = max sub.peak.val out.peak.val :=
  ⟨rfl, rfl⟩

end Indexed
end V.Borrow
