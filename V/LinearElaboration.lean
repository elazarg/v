import V.LinearPrimitiveProgress
import V.LinearLoanProgress

namespace V.Linear

/-- Keep the progress proof attached to the exact code under construction.
    Mandatory storage is conservative across alternatives, including a
    branch that a particular input will never take. -/
structure Elaborated (k : Nat) (a b : Port) where
  code : Body k a b
  mayRequireSpace : Bool
  responsive : mayRequireSpace = false → code.Responsive

namespace Elaborated
open Code
variable {k j : Nat} {a b c d x y : Port}

def proved {code : Body k a b} (ok : code.Responsive) : Elaborated k a b :=
  ⟨code, false, fun _ => ok⟩

def ofTotal (step : TotalBody k a b) : Elaborated k a b := proved step.property

/-- The only primitive with a mandatory storage request. A failed save
    cannot return an owner through a normal refusal arm. -/
def save (value : Operand k) : Elaborated k a (.pair .cell a) :=
  ⟨Code.save value, true, by simp⟩

def map (u : Elaborated j a b) (code : Body k x y)
    (preserves : u.code.Responsive → code.Responsive) : Elaborated k x y :=
  ⟨code, u.mayRequireSpace, fun h => preserves (u.responsive h)⟩

def combine (u : Elaborated k a b) (v : Elaborated k c d) (code : Body k x y)
    (preserves : u.code.Responsive → v.code.Responsive → code.Responsive) : Elaborated k x y :=
  ⟨code, u.mayRequireSpace || v.mayRequireSpace, fun h =>
    let pair := Bool.or_eq_false_iff.mp h
    preserves (u.responsive pair.1) (v.responsive pair.2)⟩

def seq (u : Elaborated k a b) (v : Elaborated k b c) : Elaborated k a c :=
  u.combine v (u.code.seq v.code) Responsive.seq

def charge (u : Elaborated k a b) (frames : Nat) : Elaborated k a b :=
  u.map (u.code.charge frames) (·.charge frames)

def together (u : Elaborated k a b) (v : Elaborated k c d) :
    Elaborated k (.pair a c) (.pair b d) :=
  u.combine v (Code.together u.code v.code) Responsive.together

def branch {name label : String} (u : Elaborated k a c) (v : Elaborated k b c) :
    Elaborated k (.choice name label a b) c :=
  u.combine v (Code.branch u.code v.code) Responsive.branch

def linked (g : Function) (args : Vector (Operand k) g.decl.params.length) :
    Elaborated k g.input g.output :=
  ⟨g.exportBody.call args, g.mayRequireSpace, fun h => (g.export_responsive h).call args⟩

def contract (g : Function) (spec : Interface g.decl.params.length)
    (ok : spec.Accepts g.input g.output g.flow) (args : Vector (Operand k) g.decl.params.length) :
    Elaborated k g.input g.output :=
  ⟨spec.link (g.body.charge 1) ok args, g.mayRequireSpace,
    fun h => ((g.responsive h).charge 1).link ok args⟩

end Elaborated
end V.Linear
