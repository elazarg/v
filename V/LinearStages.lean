import V.LinearElaboration

namespace V.Linear

/-- A proof cut records an intermediate owner, never a user-supplied
    assumption. Within a stage keep the usual right-associated analysis.
    Across cuts finish the prefix before composing the next stage. -/
inductive Stages (k : Nat) : Port → Port → Type where
  | last {a b} (code : Elaborated k a b) : Stages k a b
  | cut {a b c} (code : Elaborated k a b) (rest : Stages k b c) : Stages k a c

namespace Stages
open Code (Responsive Ready)
variable {k : Nat} {a b c d : Port}

abbrev Result (k : Nat) (a : Port) := (b : Port) × Stages k a b

private def finishWith {b : Port} (head : Elaborated k a b) : Stages k b c → Elaborated k a c
  | .last u => head.seq u
  | .cut u us => finishWith (head.seq u) us

def finish : Stages k a b → Elaborated k a b
  | .last u => u
  | .cut u us => us.finishWith u

def prepend (head : Elaborated k a b) : Stages k b c → Stages k a c
  | .last u => .last (head.seq u)
  | .cut u us => .cut (head.seq u) us

def seq {a : Port} : Stages k a b → Stages k b c → Stages k a c
  | .last u, v => v.prepend u
  | .cut u us, v => .cut u (us.seq v)

/-- A match or test is paid once, even if it contains many proof cuts. -/
def charge : Stages k a b → Stages k a b
  | .last u => .last (u.charge 0)
  | .cut u us => .cut (u.charge 0) us

private abbrev Row (x y : Port) := Port.choice "checkpoint" "left" x y

/-- Remember which continuation to run using an internal sum. This uses
    the uncharged structural injections, with no wrap, match or call tick.
    An uncut sibling waits intact until the final dispatch. -/
private def split {name label : String} (l : Elaborated k a c) (r : Elaborated k b d) :
    Elaborated k (.choice name label a b) (Row c d) :=
  (l.seq (.proved Responsive.left)).branch (r.seq (.proved Responsive.right))

private def count {a : Port} : Stages k a b → Nat
  | .last _ => 0
  | .cut _ us => 1 + us.count

def branch {a b : Port} {name label : String} (u : Stages k a c) (v : Stages k b c) :
    Stages k (.choice name label a b) c :=
  match u, v with
  | .last l, .last r => .last (l.branch r)
  | .cut l ls, .cut r rs => .cut (split l r) (ls.branch rs)
  | .cut l ls, .last r => .cut (split l (.proved Responsive.skip)) (ls.branch (.last r))
  | .last l, .cut r rs => .cut (split (.proved Responsive.skip) r) (branch (.last l) rs)
termination_by u.count + v.count
decreasing_by all_goals simp only [count] <;> omega

end Stages
end V.Linear
