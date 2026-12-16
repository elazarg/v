import V.RelinkScan
import V.ArrayChecker

namespace V.Relink

open Borrow Indexed

variable {k j d : Nat} {room r : Bool}

/-- Observations at the array boundary. Equal inputs and permissions give
    the same exit, buffer and peak depth. Only the ceiling is ordered. -/
structure Tails (a b : Tail k room r) : Prop where
  price : ∀ n, b.bound.eval n ≤ a.bound.eval n
  depth : b.depth = a.depth
  same : ∀ buf args slot,
    let x := a.run buf args slot
    let y := b.run buf args slot
    x.result = y.result ∧ x.after = y.after ∧ x.peak.val = y.peak.val

namespace Tails

theorem refl (t : Tail k room r) : Tails t t :=
  ⟨fun _ => Nat.le_refl _, rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem paid {a b : Tail k room r} (h : Tails a b) (buf : Buffer) (args : Vector Word k)
    (slot : room = true → buf.data.size < buf.capacity) :
    (b.run buf args slot).work ≤ a.bound.eval buf.data.size :=
  Nat.le_trans (b.run buf args slot).paid (h.price _)

theorem init {a b : Tail k room r} (h : Tails a b) (frame : Frame j k) :
    Tails (a.init frame) (b.init frame) := by
  refine ⟨fun n => Nat.add_le_add_left (h.price n) _, by simp [Tail.init, h.depth], ?_⟩
  intro buf args slot
  simpa only [Tail.init, Frame.run, Nat.zero_add] using h.same buf (frame.run args) slot

private def resume (t : Tail k room r) (buf : Buffer)
    (slot : room = true → buf.data.size < buf.capacity) (s : State k buf.data.size) :=
  let mid : Buffer := ⟨s.data.toArray, buf.capacity, by simpa using buf.fits⟩
  let o := t.run mid s.vars (by simpa [mid] using slot)
  (o.result, o.after, max 0 o.peak.val)

theorem indexed {a b : Tail k room r} (h : Tails a b) (pos : 0 < d)
    {x y : Block k d} (loop : Actions x y) :
    Tails (.indexed x pos a) (.indexed y pos b) := by
  constructor
  · intro n
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left n loop.rate) 3) (h.price n)
  · change max 0 b.depth = max 0 a.depth
    rw [h.depth]
  · intro buf args slot
    let start : State k buf.data.size := ⟨buf.data.toVector, args⟩
    let finish := (y.scan start).1
    let mid : Buffer := ⟨finish.data.toArray, buf.capacity, by simpa using buf.fits⟩
    have haveSlot : room = true → mid.data.size < mid.capacity := by
      simpa [mid] using slot
    obtain ⟨er, ea, ep⟩ := h.same mid finish.vars haveSlot
    have eq : resume a buf slot (x.scan start).1 = resume b buf slot (y.scan start).1 := by
      rw [loop.scan]
      exact Prod.ext er (Prod.ext ea (congrArg (max 0) ep))
    exact ⟨congrArg Prod.fst eq, congrArg (·.2.1) eq, congrArg (·.2.2) eq⟩

end Tails

/-- The source transformation re-resolves just the leading counted scans.
    The remainder of the client keeps its original closed bindings. -/
inductive Rebound (env : WordEnv) : List ArrayStmt → List ArrayStmt → Nat → Prop
  | stop (rest) : Rebound env rest rest 0
  | scan {ops linked : List IndexStmt} {rest rest' count} (cursor array d)
      (resolve : ops.mapM (IndexStmt.mapExpressions env.resolve) = .ok linked)
      (next : Rebound env rest rest' count) :
      Rebound env (.indexed cursor array d ops :: rest)
        (.indexed cursor array d linked :: rest') (count + 1)

structure Client (env : WordEnv) (fs : Table) (f : ArrayFn) (body : List ArrayStmt) where
  linked : List ArrayStmt
  count : Nat
  source : Rebound env body linked count
  before : Tail f.params.length false f.returnsWord
  after : Tail f.params.length false f.returnsWord
  original : compileTail .firstVisit fs f false f.returnsWord body = .ok before
  candidate : compileTail .firstVisit fs f false f.returnsWord linked = .ok after
  valid : Tails before after

def checkClient (env : WordEnv) (fs : Table) (f : ArrayFn) :
    (body : List ArrayStmt) → Except String (Client env fs f body)
  | .indexed cursor array d ops :: rest => do
    match arrayOK : checkArray f array with
    | .error msg => throw msg
    | .ok () =>
      if pos : 0 < d then
        let scan ← checkScan env f cursor pos ops
        let tail ← checkClient env fs f rest
        return ⟨.indexed cursor array d scan.linked :: tail.linked, tail.count + 1,
          .scan cursor array d scan.resolved tail.source,
          .indexed scan.before pos tail.before, .indexed scan.after pos tail.after,
          compileTail_indexed _ _ _ _ _ _ _ pos _ _ arrayOK scan.original tail.original,
          compileTail_indexed _ _ _ _ _ _ _ pos _ _ arrayOK scan.candidate tail.candidate,
          tail.valid.indexed pos scan.valid⟩
      else throw "index loop divisor must be positive"
  | rest => do
    match ht : compileTail .firstVisit fs f false f.returnsWord rest with
    | .error msg => throw msg
    | .ok tail => return ⟨rest, 0, .stop rest, tail, tail, ht, ht, .refl _⟩

/-- State the comparison at the same boundary as the printed normalized
    prices. A path can use more of its reservation after the change. -/
theorem Client.receipt {env : WordEnv} {fs : Table} {f : ArrayFn} {body : List ArrayStmt}
    (c : Client env fs f body) (frame : Frame j f.params.length)
    (buf : Buffer) (args : Vector Word j) :
    let a := c.before.init frame
    let b := c.after.init frame
    let x := a.run buf args (by intro h; contradiction)
    let y := b.run buf args (by intro h; contradiction)
    x.result = y.result ∧ x.after = y.after ∧ x.peak.val = y.peak.val ∧
    y.work ≤ b.bound.normalize.eval buf.data.size ∧
    b.bound.normalize.eval buf.data.size ≤ a.bound.normalize.eval buf.data.size := by
  have h := c.valid.init frame
  obtain ⟨er, ea, ep⟩ := h.same buf args (by intro h; contradiction)
  simp only [Cost.eval_normalize]
  exact ⟨er, ea, ep, ((c.after.init frame).run buf args (by intro h; contradiction)).paid, h.price _⟩

/-- The proof is checked before rendering the price pair. Local
    initializers are unchanged and charged on both sides. -/
def compareClient (reference candidate : Table) (name : String) : Except String String := do
  if ModuleName.isPrivate name then throw "scan checking requires a public function"
  let some fn := reference.functions.find? (·.decl.name == name)
    | throw s!"reference has no array function '{name}'"
  let f := fn.decl
  let .indexed .. :: _ := f.body
    | throw s!"'{name}' must begin with a counted index loop"
  let env : WordEnv := candidate.words.foldl (fun acc p => acc.insert p.1 (0, p.2)) {}
  let locals ← prepareLocals f
  let scope := { f with params := locals.names }
  let checked ← checkClient env reference scope f.body
  let before := (checked.before.init locals.frame).bound.normalize
  let after := (checked.after.init locals.frame).bound.normalize
  let unit := if checked.count == 1 then "scan" else "scans"
  return s!"verified {name}: {checked.count} leading {unit}, same buffer, result and peak frames, steps {after.pretty} ≤ {before.pretty}"

end V.Relink
