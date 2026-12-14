import V.ArrayChecker
import V.Reservation

namespace V.ArrayPricing

inductive Implementation where
  | array (fn : Borrow.Function)
  | stream (fn : Borrow.StreamFn)

/-- A named target is determined by two independent lowering choices.
    Parsing a CLI target and reporting an inferred price use the same spelling. -/
structure Mode where
  inlineCalls : Bool := false
  allVisits : Bool := false
  deriving DecidableEq

def Mode.name (p : Mode) : String :=
  (if p.inlineCalls then "inline" else "direct") ++ (if p.allVisits then "-all" else "")

def Mode.choices : List Mode :=
  [{}, { inlineCalls := true }, { allVisits := true }, { inlineCalls := true, allVisits := true }]

def Mode.parse (name : String) : Option Mode :=
  choices.find? (·.name == name)

structure Price where
  implementation : Implementation
  inlineCalls : Bool
  allVisits : Bool := false

def Price.mode (p : Price) : String := Mode.name ⟨p.inlineCalls, p.allVisits⟩

def Price.name (p : Price) : String :=
  match p.implementation with
  | .array f => f.decl.name
  | .stream f => f.decl.name

def Price.bound (p : Price) : Cost :=
  match p.implementation with
  | .array f => f.code.bound
  | .stream f => f.bound

def Price.frames (p : Price) : Nat :=
  match p.implementation with
  | .array f => 1 + f.code.depth
  | .stream f => 1 + f.depth

/-- A concrete length quote excludes the external invocation tick, just
    like a body contract. No dummy buffers or word arguments are needed. -/
def Price.quote (p : Price) (len capacity : Nat) (readers : List Nat)
    (words : Option (List Nat) := none) : Except String Nat := do
  if capacity < len then throw s!"destination length {len} exceeds capacity {capacity}"
  let arity := match p.implementation with
    | .array _ => 0
    | .stream f => f.decl.inputs.length
  if readers.length != arity then
    throw s!"'{p.name}' expects {arity} input lengths, got {readers.length}"
  match p.implementation with
  | .array f =>
    -- A parameterless helper already has a complete argument list.
    if words.isNone && !f.decl.params.isEmpty then return f.code.entryCost len capacity
    return f.entryCost len capacity (← Borrow.wordArgs f.decl (words.getD []))
  | .stream f =>
    let args ← match words with
      | none => pure []
      | some values => Vector.toList <$> Borrow.wordArgs f.decl values
    return f.plan.atLengths len capacity readers args

private def find (table : Borrow.Table) (name : String) (inlineCalls : Bool)
    (allVisits : Bool := false) : Except String Price := do
  if ModuleName.isPrivate name then throw s!"unknown array function: {name}"
  if let some f := table.functions.find? (·.decl.name == name) then
    return ⟨.array f, inlineCalls, allVisits⟩
  if let some f := table.streams.find? (·.decl.name == name) then
    return ⟨.stream f, inlineCalls, allVisits⟩
  throw s!"unknown array function: {name}"

/-- Source contracts must be valid before inspecting a target derivation. -/
def infer (pool : Pool) (name : String) (inlineCalls : Bool) (allVisits : Bool := false) :
    Except String Price := do
  let source ← Borrow.link pool
  let direct ← find source name false
  if allVisits then
    find (← Borrow.linkAllVisits inlineCalls pool source) name inlineCalls true
  else if inlineCalls then
    find (← Borrow.linkInline pool source) name true
  else
    return direct

structure CertifiedPrice (stepCap : Option Cost) (frameCap : Option Nat) where
  inferred : Price
  steps : ∀ cap, stepCap = some cap → ∀ n, inferred.bound.eval n ≤ cap.eval n
  capacity : ∀ cap, frameCap = some cap → inferred.frames ≤ cap

private def checkSteps (price : Price) : (limit : Option Cost) →
    Except String (PLift (∀ cap, limit = some cap → ∀ n, price.bound.eval n ≤ cap.eval n))
  | none => .ok ⟨by simp⟩
  | some limit => do
    let some proof := price.bound.proveBound limit
      | throw s!"target budget failed: {price.bound.boundFailure limit}"
    return ⟨by
      intro cap h n
      obtain rfl := Option.some.inj h
      exact proof.sound n⟩

private def checkCapacity (price : Price) : (limit : Option Nat) →
    Except String (PLift (∀ cap, limit = some cap → price.frames ≤ cap))
  | none => .ok ⟨by simp⟩
  | some limit =>
    if fits : price.frames ≤ limit then
      .ok ⟨by
        intro cap h
        obtain rfl := Option.some.inj h
        exact fits⟩
    else
      .error s!"target frame budget failed: needs {price.frames} frames, capacity {limit}"

def certify (price : Price) (steps : Option Cost) (frames : Option Nat) :
    Except String (CertifiedPrice steps frames) := do
  let cost ← checkSteps price steps
  let capacity ← checkCapacity price frames
  return ⟨price, cost.down, capacity.down⟩

private def searchMode (pool : Pool) (source : Borrow.Table) (price : Price)
    (steps : Option Cost) (frames : Option Nat) :
    Except String (CertifiedPrice steps frames) := do
  match certify price steps frames with
  | .ok certified => return certified
  | .error first =>
    -- Loop rules affect steps but leave frame depth unchanged.
    if steps.isNone || !(checkCapacity price frames).isOk then
      throw first
    let alternative ← find (← Borrow.linkAllVisits price.inlineCalls pool source)
      price.name price.inlineCalls true
    match certify alternative steps frames with
    | .ok certified => return certified
    | .error second =>
      if first == second then throw first
      throw s!"{first}\n{alternative.mode}: {second}"

/-- Try both loop derivations in each call mode, with direct pricing first.
    Direct calls through explicit source contracts keep their published bounds. -/
def search (pool : Pool) (name : String) (steps : Option Cost) (frames : Option Nat) :
    Except String (CertifiedPrice steps frames) := do
  let source ← Borrow.link pool
  let direct ← find source name false
  match searchMode pool source direct steps frames with
  | .ok price => return price
  | .error first =>
    let inline ← find (← Borrow.linkInline pool source) name true
    match searchMode pool source inline steps frames with
    | .ok price => return price
    | .error second =>
      throw s!"no certified target for '{name}':\ndirect: {first}\ninline: {second}"

end V.ArrayPricing
