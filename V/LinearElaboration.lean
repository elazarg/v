import V.LinearAmortized
import V.LinearScopeProgress

namespace V.Linear

/-- Keep the progress proof attached to the exact code under construction.
    Mandatory storage is conservative across alternatives, including a
    branch that a particular input will never take. -/
structure Elaborated (k : Nat) (a b : Port) where
  code : Body k a b
  requiredSpace : Form k
  ready : code.Ready requiredSpace
  /-- Unsupported operations and contracts without an amortized clause
      discard this proof without changing the ordinary effect derivation. -/
  estimate : Option (Potential.Estimate code) := none

namespace Elaborated

def arguments (name : String) (arity : Nat) (args : List α) :
    Except String (Vector α arity) := do
  if h : args.toArray.size = arity then return ⟨args.toArray, h⟩
  else throw s!"'{name}' expects {arity} word arguments, got {args.length}"

def expect (actual expected : Port) : Except String (PLift (actual = expected)) :=
  if h : actual = expected then .ok ⟨h⟩
  else .error s!"expected '{expected.name}', found '{actual.name}'"

abbrev Result (k : Nat) (a : Port) := (b : Port) × Elaborated k a b

open Code
variable {k j : Nat} {a b c d x y : Port}

def budget (u : Elaborated k a b) := u.estimate.map Potential.Estimate.budget

def proved {code : Body k a b} (ok : code.Responsive)
    (estimate : Option (Potential.Estimate code) := none) : Elaborated k a b :=
  ⟨code, .const 0, .ofResponsive ok, estimate⟩

def ofTotal (step : TotalBody k a b) : Elaborated k a b := proved step.property

/-- The only primitive with a mandatory storage request. A failed save
    cannot return an owner through a normal refusal arm. -/
def save (value : Operand k) : Elaborated k a (.pair .cell a) :=
  ⟨Code.save value, .const 1, .save value, none⟩

/-- Infer the allowance from the proof rule for this combinator. -/
def map (u : Elaborated j a b) (code : Body k x y) {req : Form k}
    (preserves : u.code.Ready u.requiredSpace → code.Ready req)
    (estimate : Option (Potential.Estimate code) := none) : Elaborated k x y :=
  ⟨code, req, preserves u.ready, estimate⟩

def combine (u : Elaborated k a b) (v : Elaborated k c d) (code : Body k x y) {req : Form k}
    (preserves : u.code.Ready u.requiredSpace → v.code.Ready v.requiredSpace → code.Ready req)
    (estimate : Option (Potential.Estimate code) := none) :
    Elaborated k x y :=
  ⟨code, req, preserves u.ready v.ready, estimate⟩

def seq (u : Elaborated k a b) (v : Elaborated k b c) : Elaborated k a c :=
  u.combine v (u.code.seq v.code) Ready.seq
    (do return (← u.estimate).seq (← v.estimate))

def reprice (u : Elaborated k a b) : Elaborated k a b :=
  match u.estimate with
  | some x => ⟨x.reprice, u.requiredSpace, u.ready.of_run x.same_run,
      some (x.transfer x.same_run)⟩
  | none => u

/-- Capacity substitution can compound only when both halves may reserve
    slots. Preserve the ordinary derivation for a single attempt. -/
def pricedSeq (u : Elaborated k a b) (v : Elaborated k b c) : Elaborated k a c :=
  let joined := u.seq v
  if u.budget.any (fun x => !x.width.dominated (.const 0)) &&
      v.budget.any (fun x => !x.width.dominated (.const 0)) then
    joined.reprice
  else joined

def charge (u : Elaborated k a b) (frames : Nat) : Elaborated k a b :=
  u.map (u.code.charge frames) (·.charge frames) (u.estimate.map (·.charge frames))

def first (u : Elaborated k a b) (c : Port) : Elaborated k (.pair a c) (.pair b c) :=
  u.map (Code.first u.code) Ready.first (u.estimate.map (·.first c))

def second (u : Elaborated k a b) (c : Port) : Elaborated k (.pair c a) (.pair c b) :=
  u.map (Code.second u.code) Ready.second (u.estimate.map (·.second c))

def bindRange (u : Elaborated (k+1) a b) (read : Vector Word k → a.El → Word) (cap : Operand k)
    (bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val) (cost : Nat) (lo : Operand k)
    (low : ∀ xs x, (lo.read xs).val ≤ (read xs x).val) : Elaborated k a b :=
  u.map (Code.bindRange read cap bound cost u.code lo low) Ready.bindRange
    (u.estimate.map (·.bindRange read cap bound cost lo low))

def bindTimed (u : Elaborated (k+1) a b) (cost : Nat)
    (read : Vector Word k → a.El → Timed Word cost) : Elaborated k a b :=
  u.map (Code.bindTimed cost read u.code) Ready.bindTimed (u.estimate.map (·.bindTimed cost read))

def together (u : Elaborated k a b) (v : Elaborated k c d) :
    Elaborated k (.pair a c) (.pair b d) :=
  u.combine v (Code.together u.code v.code) Ready.together
    (do return (← u.estimate).together (← v.estimate))

def branch {name label : String} (u : Elaborated k a c) (v : Elaborated k b c) :
    Elaborated k (.choice name label a b) c :=
  u.combine v (Code.branch u.code v.code) Ready.branch
    (do return (← u.estimate).branch (← v.estimate))

def linked (g : Function) (args : Vector (Operand k) g.decl.params.length)
    (estimate : Option (Potential.Estimate g.body) := none) :
    Elaborated k g.input g.output :=
  ⟨g.exportBody.call args, _, g.export_ready.call args,
    estimate.map (fun x => Potential.Estimate.exportCall g x args)⟩

/-- Use a declared allowance verbatim, even when this implementation
    needs less. Older interfaces certify receipts only, so progress at
    those boundaries still depends on the selected provider. -/
def contract (g : Function) (spec : Interface g.decl.params.length)
    (ok : spec.Conforms (a := g.input) (out := g.output) (g.body.charge 1))
    (args : Vector (Operand k) g.decl.params.length) : Elaborated k g.input g.output :=
  let code := spec.link (g.body.charge 1) ok.accepts args
  let estimate := spec.linkEstimate ok args
  match h : spec.progress with
  | some r => ⟨code, r.pass args, (ok.ready r h).link ok.accepts args, estimate⟩
  | none => ⟨code, _, (g.ready.charge 1).link ok.accepts args, estimate⟩

def checkAmortized (names : List String) (e : Elaborated names.length a b)
    (claim : Option (Expr × Expr)) :
    Except String {cap : Option (Potential.Budget names.length) // ∀ u ∈ cap,
      Potential.Valid (a := a) (b := b) (e.code.charge 1) u.paid u.width} := do
  let ⟨cap, ok⟩ ← Potential.Budget.check names (e.charge 1).budget claim
  return ⟨cap, fun u hu => Potential.valid_of_check (x := (e.charge 1).estimate) (ok u hu)⟩

/-- Discharge the public promise on the implementation before exporting
    it. Unlike a receipt bound, this must hold before any exit is known. -/
def checkProgress (names : List String) (e : Elaborated names.length a b) (claim : Option Expr) :
    Except String {cap : Option (Form names.length) //
      ∀ r ∈ cap, (e.code.charge 1).Ready r} := do
  let some expr := claim | return ⟨none, by simp⟩
  let cap ← compileCap names expr
  if h : e.requiredSpace.dominated cap then
    return ⟨some cap, by
      intro r hr
      simp at hr
      subst r
      exact (e.ready.charge 1).weaken (Form.eval_le_of_dominated h)⟩
  else
    throw s!"cannot prove progress with {cap.pretty names} free_cells, inferred allowance {e.requiredSpace.pretty names}"

end Elaborated
end V.Linear
