import V.LinearMeasurePath

namespace V.Linear
open Owned

/-- A public lower bound can come from a word or from one incoming
    owner. A projected amount is always a usable word-sized request. -/
inductive MeasureFloor (k : Nat) where
  | word (op : Operand k)
  | input (source : MeasurePath)
  deriving DecidableEq

namespace MeasureFloor

def lower (ctx : Context) (input : Tags) : MeasureFloor k → Endpoint
  | .word op => (op.range ctx).lower
  | .input path => (path.read input).clip

/-- Analyze the incoming projection with a fresh symbolic amount.
    All word arguments are unknown here so none can alias the mark. -/
def probe (p : Path) : MeasureFloor k → Option Tags
  | .word _ => p.run .hole
  | .input path => p.runWith Context.unknown (path.mark (.param 0))

def expected : MeasureFloor k → Endpoint
  | .word op => op.endpoint
  | .input _ => .param 0

end MeasureFloor

structure PublicMeasure (k : Nat) where
  prefixTags : List Bool
  path : MeasurePath
  floor : MeasureFloor k
  deriving DecidableEq

structure MeasureProof (flow : Flow k) extends PublicMeasure k where
  exitName : Option String
  statement : String
  valid : ∀ edge ∈ flow.edges, ∀ t,
    (floor.probe edge.1).bind (Tags.strip prefixTags) = some t →
      floor.expected.le (path.read t) = true

namespace MeasureProof

def check (flow : Flow k) (exitName : Option String) (statement : String)
    (d : PublicMeasure k) : Except String (MeasureProof flow) := do
  let supports := fun edge : Path × Effect k =>
    ((d.floor.probe edge.1).bind (Tags.strip d.prefixTags)).all fun t =>
      d.floor.expected.le (d.path.read t)
  if h : flow.edges.all supports then
    return ⟨d, exitName, statement, by
      intro e mem t ht
      have yes := List.all_eq_true.mp h e mem
      simpa [supports, ht] using yes⟩
  else if statement.startsWith "spare " then
    throw s!"cannot prove spare lower bound for this output component ({statement})"
  else throw s!"cannot prove {statement} for this output component"

def pretty (cert : MeasureProof f) (owner : String) : String :=
  let label := match cert.exitName with
    | none => "all exits"
    | some tag => s!"on {owner}.{tag}"
  s!"  {label} verified {cert.statement}"

/-- An actual output is independent of symbolic valuations. The same
    argument works for a scalar bound and a resource-to-resource bound. -/
theorem sound {flow : Flow k} {A B : Type} [Footprint A] [Footprint B] [Tagged A] [Tagged B]
    {x : A} {s : Nat} {xs : Vector Word k} {r : Receipt x B s}
    (cert : MeasureProof flow) (h : flow.Covers xs r)
    {payload : Tags} (ret : tags r.out = payload.prepend cert.prefixTags)
    {ctx : Context} {v : Valuation} {input : Tags}
    (valid : Context.Valid ctx v xs) (available : input.Fits v (tags x))
    (concrete : ∀ w, (cert.path.read payload).eval w = (cert.path.read payload).eval v) :
    (cert.floor.lower ctx input).eval v ≤ (cert.path.read payload).eval v := by
  obtain ⟨p, e, mem, rel, _⟩ := h
  have run {env : Valuation} {context : Context} {a : Tags}
      (args : Context.Valid context env xs) (fit : a.Fits env (tags x))
      (probe : cert.floor.probe p = p.runWith context a) :
      cert.floor.expected.eval env ≤ (cert.path.read payload).eval v := by
    obtain ⟨t, ht, ok, _⟩ := rel args fit
    rw [ret] at ok
    obtain ⟨u, hu, trueOut⟩ := ok.strip cert.prefixTags
    have bound := Endpoint.le_sound (cert.valid (p,e) mem u (by simp [probe, ht, hu])) env
    rw [← concrete env]
    exact Nat.le_trans bound (cert.path.mono trueOut)
  cases eq : cert.floor with
  | word op =>
    have bound := run (Context.identity_valid xs) .hole (by rw [eq]; rfl)
    rw [eq, MeasureFloor.expected, Operand.eval_endpoint] at bound
    exact Nat.le_trans (op.range_valid valid).1 bound
  | input path =>
    have le : (path.read input).clip.eval v ≤ (path.read (tags x)).clip.eval v := by
      rw [Endpoint.eval_clip, Endpoint.eval_clip]
      have := path.mono available
      omega
    apply Nat.le_trans le
    by_cases pos : 0 < (path.read (tags x)).clip.eval v
    · obtain ⟨w, hw, fit⟩ := path.seed (tags x) v pos
      have bound := run (Context.unknown_valid _ xs) fit (by rw [eq]; rfl)
      rw [eq] at bound
      rw [← hw]
      exact bound
    · exact Nat.le_trans (Nat.le_of_not_gt pos) (Nat.zero_le _)

end MeasureProof
private theorem read_fields (fields : List Bool) (t : Tags) :
    MeasurePath.read (fields.map MeasureStep.field) t = (t.component fields).freeSlots := by
  induction fields generalizing t with
  | nil => rfl
  | cons b bs ih =>
    rw [Tags.component, ← ih]
    have hole : MeasurePath.read (bs.map MeasureStep.field) .hole = .lit 0 := by
      cases bs with
      | nil => rfl
      | cons head _ => cases head <;> rfl
    cases b <;> cases t <;> simp [Tags.side, MeasurePath.read, hole]

/-- Specialize the general evidence to obtain the concrete in-place
    reservation theorem for a word bound on an exposed array. -/
def MeasureProof.asSpare {f : Flow k} (c : MeasureProof f) (fields : List Bool)
    (width : Operand k) (path : c.path = fields.map MeasureStep.field)
    (source : c.floor = .word width) : SpareProof f :=
  ⟨c.exitName, c.prefixTags, fields, width, by
    intro e mem t ht
    have proof := c.valid e mem t
    rw [source, path, read_fields] at proof
    exact proof ht⟩

end V.Linear
