import V.ScanProgram

namespace V.Relink

open Borrow Indexed

variable {k j d : Nat} {room r : Bool}

/-- Observations at the array boundary. Equal inputs and permissions give
    the same exit, buffer and peak depth. Only the ceiling is ordered. -/
structure Tails (a b : Tail k room r) : Prop extends Same a b where
  price : ∀ n, b.bound.eval n ≤ a.bound.eval n

namespace Tails

theorem refl (t : Tail k room r) : Tails t t :=
  ⟨.refl _, fun _ => Nat.le_refl _⟩

theorem paid {a b : Tail k room r} (h : Tails a b) (buf : Buffer) (args : Vector Word k)
    (slot : room = true → buf.data.size < buf.capacity) :
    (b.run buf args slot).work ≤ a.bound.eval buf.data.size :=
  Nat.le_trans (b.run buf args slot).paid (h.price _)

theorem init {a b : Tail k room r} (h : Tails a b) (frame : Frame j k) :
    Tails (a.init frame) (b.init frame) := by
  refine ⟨⟨by simp [Tail.init, h.depth], ?_⟩, fun n => Nat.add_le_add_left (h.price n) _⟩
  intro buf args slot
  simpa only [Tail.init, Frame.run, Nat.zero_add] using h.same buf (frame.run args) slot

end Tails

/-- The syntactic count covers both alternatives, even if one is
    unreachable for every input seen by a particular driver. -/
private structure Rewrite (env : WordEnv) (f : ArrayFn) (body : List ArrayStmt) where
  linked : List ArrayStmt
  count : Nat
  source : Rebound env f body linked count

private def hasCounted : RepeatStmt → Bool
  | .step _ rest => hasCounted rest
  | .branch _ l r rest | .probe _ _ l r rest =>
    hasCounted l || hasCounted r || hasCounted rest
  | .nested (.counted ..) .. => true
  | .nested _ body rest => hasCounted body || hasCounted rest
  | .done | .stop | .next _ => false

private def unsupportedScan : ArrayStmt → Bool
  | .bounded limit body => (limit matches .counted ..) || hasCounted body
  | .atIndex _ _ _ hit miss => hasCounted hit || hasCounted miss
  | _ => false

private def rewriteScans (env : WordEnv) (f : ArrayFn) :
    (body : List ArrayStmt) → Except String (Rewrite env f body)
  | [] => return ⟨[], 0, .done⟩
  | .indexed cursor array d ops :: rest => do
    if pos : 0 < d then
      let c ← checkScan env f cursor pos ops
      let t ← rewriteScans env f rest
      return ⟨.indexed cursor array d c.linked :: t.linked, t.count + 1, .scan array c t.source⟩
    else throw "index loop divisor must be positive"
  | .branch test yes no :: rest => do
    let t ← rewriteScans env f rest
    let l ← rewriteScans env f yes
    let r ← rewriteScans env f no
    return ⟨.branch test l.linked r.linked :: t.linked, l.count + r.count + t.count,
      .branch test l.source r.source t.source⟩
  | s :: rest => do
    if unsupportedScan s then
      throw "--scan requires straight-line counted bodies throughout the client"
    if h : context s then
      let t ← rewriteScans env f rest
      return ⟨s :: t.linked, t.count, .step s h t.source⟩
    else throw "internal error while relinking scan control"
termination_by body => sizeOf body
decreasing_by all_goals simp_wf; omega

/-- One complete program under both bindings. Compare both ordinary and
    spare prices because the pool can use either at preflight. -/
structure Client (env : WordEnv) (fs : Table) (f : ArrayFn) (body : List ArrayStmt) where
  linked : List ArrayStmt
  count : Nat
  source : Rebound env f body linked count
  before : Routine f.params.length f.returnsWord
  after : Routine f.params.length f.returnsWord
  original : compileProgram .firstVisit fs f f.returnsWord body = .ok before
  candidate : compileProgram .firstVisit fs f f.returnsWord linked = .ok after
  valid : Routines before after
  price : ∀ n, after.code.bound.eval n ≤ before.code.bound.eval n
  spare : ∀ n, after.code.spareBound.eval n ≤ before.code.spareBound.eval n

def checkClient (env : WordEnv) (fs : Table) (f : ArrayFn) (body : List ArrayStmt) :
    Except String (Client env fs f body) := do
  let t ← rewriteScans env f body
  match ha : compileProgram .firstVisit fs f f.returnsWord body,
        hb : compileProgram .firstVisit fs f f.returnsWord t.linked with
  | .error msg, _ | _, .error msg => throw msg
  | .ok a, .ok b =>
    let some price := b.code.bound.proveBound a.code.bound
      | throw (b.code.bound.boundFailure a.code.bound)
    let some spare := b.code.spareBound.proveBound a.code.spareBound
      | throw ("spare: " ++ b.code.spareBound.boundFailure a.code.spareBound)
    return ⟨t.linked, t.count, t.source, a, b, ha, hb, t.source.program _ _ _ _ _ ha hb,
      price.sound, spare.sound⟩

namespace Client
variable {env : WordEnv} {fs : Table} {f : ArrayFn} {body : List ArrayStmt}
    (c : Client env fs f body)

/-- The fixed case provides the exact relation used by the owning loan. -/
theorem fixed {a : Tail f.params.length false f.returnsWord} (ha : c.before = .fixed a) :
    ∃ b, c.after = .fixed b ∧ Tails a b := by
  have h := c.valid
  have price := c.price
  rw [ha] at h price
  generalize e : c.after = q at *
  cases h with
  | fixed same => exact ⟨_, rfl, same, price⟩

private theorem initPrice (frame : Frame j f.params.length) (n : Nat) :
    let a := (c.before.init frame).code
    let b := (c.after.init frame).code
    b.bound.eval n ≤ a.bound.eval n ∧ b.spareBound.eval n ≤ a.spareBound.eval n := by
  have h := c.price n
  have hs := c.spare n
  cases ha : c.before <;> cases hb : c.after <;> rw [ha, hb] at h hs <;>
    exact ⟨Nat.add_le_add_left h frame.cost, Nat.add_le_add_left hs frame.cost⟩

/-- Initialization, preparation and all exit paths are included. Only
    ceilings are ordered. Each input can have a different refund. -/
theorem receipt (frame : Frame j f.params.length) (buf : Buffer) (args : Vector Word j) (space : Nat) :
    let a := (c.before.init frame).code
    let b := (c.after.init frame).code
    let x := a.run buf args space
    let y := b.run buf args space
    x.result = y.result ∧ x.after = y.after ∧ x.scratch = y.scratch ∧ x.peak.val = y.peak.val ∧
    y.work ≤ b.entryCost buf.data.size buf.capacity ∧
    b.entryCost buf.data.size buf.capacity ≤ a.entryCost buf.data.size buf.capacity ∧
    b.bound.normalize.eval buf.data.size ≤ a.bound.normalize.eval buf.data.size ∧
    b.spareBound.normalize.eval buf.data.size ≤ a.spareBound.normalize.eval buf.data.size := by
  obtain ⟨er, ea, es, ep⟩ := (c.valid.init frame).code.same buf args space
  obtain ⟨h, hs⟩ := c.initPrice frame buf.data.size
  simp only [Cost.eval_normalize]
  refine ⟨er, ea, es, ep, Program.entryPaid _ _ _ _, ?_, h, hs⟩
  unfold Program.entryCost
  split <;> omega

end Client

/-- The proof is checked before rendering the price pair. Local
    initializers are unchanged and charged on both sides. -/
def compareClient (reference candidate : Table) (name : String) : Except String String := do
  if ModuleName.isPrivate name then throw "scan checking requires a public function"
  let some fn := reference.functions.find? (·.decl.name == name)
    | throw s!"reference has no array function '{name}'"
  let f := fn.decl
  let env : WordEnv := candidate.words.foldl (fun acc p => acc.insert p.1 (0, p.2)) {}
  let locals ← prepareLocals f
  let scope := { f with params := locals.names }
  let checked ← checkClient env reference scope f.body
  if checked.count == 0 then throw s!"'{name}' has no counted index loop"
  let before := (checked.before.init locals.frame).code
  let after := (checked.after.init locals.frame).code
  let spare := match checked.before with
    | .fixed _ => ""
    | .growing _ => s!", spare {after.spareBound.normalize.pretty} ≤ {before.spareBound.normalize.pretty}"
  let unit := if checked.count == 1 then "scan" else "scans"
  return s!"verified {name}: {checked.count} counted {unit}, same exit, buffer, scratch and peak frames, steps {after.bound.normalize.pretty} ≤ {before.bound.normalize.pretty}{spare}"

end V.Relink
