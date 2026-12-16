import V.LinearElaboration

namespace V.Linear

/-- A checkpoint uses exactly the same proof obligation as a published
    measure. Internal dispatch adds a tag to identify the active arm. -/
structure MeasureGoal (k : Nat) where
  statement : String
  claim : PublicMeasure k
  line : Nat := 0

def MeasureGoal.enter (right : Bool) (g : MeasureGoal k) : MeasureGoal k :=
  { g with claim.prefixTags := right :: g.claim.prefixTags }

private def checkGoals (flow : Flow k) (goals : List (MeasureGoal k)) : Except String Unit := do
  for goal in goals do
    discard <| (MeasureProof.check flow none goal.statement goal.claim).mapError
      fun msg => s!"line {goal.line}: checkpoint: {msg}"

/-- A proof cut records an intermediate owner, never a user-supplied
    assumption. Within a stage keep the usual right-associated analysis.
    Across cuts finish the prefix before composing the next stage. -/
inductive Stages (k : Nat) : Port → Port → Type where
  | last {a b} (code : Elaborated k a b) : Stages k a b
  | cut {a b c} (code : Elaborated k a b) (goals : List (MeasureGoal k)) (rest : Stages k b c) : Stages k a c

-- Reject oversized coefficients before another composition or rendering.
def coefficientBits := 4096

def coefficientFits (n : Nat) : Bool := n.log2 < coefficientBits

def Form.fits (a : Form k) : Bool :=
  coefficientFits a.base && coefficientFits a.cap && a.weights.toArray.all coefficientFits

namespace Stages
open Code (Responsive)
variable {k : Nat} {a b c d : Port}

abbrev Result (k : Nat) (a : Port) := (b : Port) × Stages k a b

private def timeFits (a : Time k) : Bool :=
  a.linear.fits && a.terms.all (fun (_, n) => coefficientFits n)

private def upperFits (a : Upper k) : Bool := timeFits a.head && a.tail.all timeFits

private def checkSize (u : Elaborated k a b) : Except String Unit := do
  unless u.requiredSpace.fits && u.code.flow.edges.all (fun (_, e) =>
    e.growth.fits && timeFits e.debit && upperFits e.peak && upperFits e.grant) do
    throw s!"ownership bound exceeds the {coefficientBits}-bit coefficient limit"

def checkHead : Stages k a b → Except String Unit
  | .last u => checkSize u
  | .cut u _ _ => checkSize u

/-- Check each goal against the accumulated prefix. No new fact is
    inserted into the continuation, even when the check succeeds. -/
private def finishWith {b : Port} (head : Elaborated k a b) :
    Stages k b c → Except String (Elaborated k a c)
  | .last u => do
    let done := head.seq u
    checkSize done
    return done
  | .cut u goals us => do
    let done := head.seq u
    checkSize done
    checkGoals done.code.flow goals
    finishWith done us

def finish : Stages k a b → Except String (Elaborated k a b)
  | .last u => do checkSize u; return u
  | .cut u goals us => do
    checkSize u
    checkGoals u.code.flow goals
    us.finishWith u

def prepend (head : Elaborated k a b) : Stages k b c → Stages k a c
  | .last u => .last (head.seq u)
  | .cut u goals us => .cut (head.seq u) goals us

def seq {a : Port} : Stages k a b → Stages k b c → Stages k a c
  | .last u, v => v.prepend u
  | .cut u goals us, v => .cut u goals (us.seq v)

/-- A match or test is paid once, even if it contains many proof cuts. -/
def charge : Stages k a b → Stages k a b
  | .last u => .last (u.charge 0)
  | .cut u goals us => .cut (u.charge 0) goals us

private abbrev Row (x y : Port) := Port.choice "checkpoint" "left" x y

/-- Remember which continuation to run using an internal sum. This uses
    the uncharged structural injections, with no wrap, match or call tick.
    An uncut sibling waits intact until the final dispatch. -/
private def split {name label : String} (l : Elaborated k a c) (r : Elaborated k b d) :
    Elaborated k (.choice name label a b) (Row c d) :=
  (l.seq (.proved Responsive.left)).branch (r.seq (.proved Responsive.right))

private def count {a : Port} : Stages k a b → Nat
  | .last _ => 0
  | .cut _ _ us => 1 + us.count

def branch {a b : Port} {name label : String} (u : Stages k a c) (v : Stages k b c) :
    Stages k (.choice name label a b) c :=
  match u, v with
  | .last l, .last r => .last (l.branch r)
  | .cut l x ls, .cut r y rs =>
    .cut (split l r) (x.map (MeasureGoal.enter false) ++ y.map (MeasureGoal.enter true)) (ls.branch rs)
  | .cut l x ls, .last r =>
    .cut (split l (.proved Responsive.skip)) (x.map (MeasureGoal.enter false)) (ls.branch (.last r))
  | .last l, .cut r y rs =>
    .cut (split (.proved Responsive.skip) r) (y.map (MeasureGoal.enter true)) (branch (.last l) rs)
termination_by u.count + v.count
decreasing_by all_goals simp only [count] <;> omega

end Stages
end V.Linear
