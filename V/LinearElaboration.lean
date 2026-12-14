import V.LinearPrimitiveProgress
import V.LinearLoanProgress

namespace V.Linear

/-- Keep the progress proof attached to the exact code under construction.
    Mandatory storage is conservative across alternatives, including a
    branch that a particular input will never take. -/
structure Elaborated (k : Nat) (a b : Port) where
  code : Body k a b
  requiredSpace : Form k
  ready : code.Ready requiredSpace

namespace Elaborated
open Code
variable {k j : Nat} {a b c d x y : Port}

def proved {code : Body k a b} (ok : code.Responsive) : Elaborated k a b :=
  ⟨code, .const 0, .ofResponsive ok⟩

def ofTotal (step : TotalBody k a b) : Elaborated k a b := proved step.property

/-- The only primitive with a mandatory storage request. A failed save
    cannot return an owner through a normal refusal arm. -/
def save (value : Operand k) : Elaborated k a (.pair .cell a) :=
  ⟨Code.save value, .const 1, .save value⟩

/-- Infer the allowance from the proof rule for this combinator. -/
def map (u : Elaborated j a b) (code : Body k x y) {req : Form k}
    (preserves : u.code.Ready u.requiredSpace → code.Ready req) : Elaborated k x y :=
  ⟨code, req, preserves u.ready⟩

def combine (u : Elaborated k a b) (v : Elaborated k c d) (code : Body k x y) {req : Form k}
    (preserves : u.code.Ready u.requiredSpace → v.code.Ready v.requiredSpace → code.Ready req) :
    Elaborated k x y :=
  ⟨code, req, preserves u.ready v.ready⟩

def seq (u : Elaborated k a b) (v : Elaborated k b c) : Elaborated k a c :=
  u.combine v (u.code.seq v.code) Ready.seq

def charge (u : Elaborated k a b) (frames : Nat) : Elaborated k a b :=
  u.map (u.code.charge frames) (·.charge frames)

def together (u : Elaborated k a b) (v : Elaborated k c d) :
    Elaborated k (.pair a c) (.pair b d) :=
  u.combine v (Code.together u.code v.code) Ready.together

def branch {name label : String} (u : Elaborated k a c) (v : Elaborated k b c) :
    Elaborated k (.choice name label a b) c :=
  u.combine v (Code.branch u.code v.code) Ready.branch

def linked (g : Function) (args : Vector (Operand k) g.decl.params.length) :
    Elaborated k g.input g.output :=
  ⟨g.exportBody.call args, _, g.export_ready.call args⟩

def contract (g : Function) (spec : Interface g.decl.params.length)
    (ok : spec.Accepts g.input g.output g.flow) (args : Vector (Operand k) g.decl.params.length) :
    Elaborated k g.input g.output :=
  ⟨spec.link (g.body.charge 1) ok args, _, (g.ready.charge 1).link ok args⟩

end Elaborated
end V.Linear
