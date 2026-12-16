import V.Diagnostics
import V.LinearTypes
import V.LinearStages
import V.LinearLoanElaboration
import V.LinearDistribute
import V.LinearReorder
import V.LinearLocalPrice
import V.WordTime

namespace V.Linear
open V.Linear.Code (Responsive Ready)
open Elaborated (arguments expect Result)

private def target (fs : List Function) (name : String) : Except String Function := do
  let some f := fs.find? (·.decl.name == name) | throw s!"unknown ownership function '{name}'"
  return f

def resolve (fs : List Function) (name : String) (args : List Nat) :
    Except String ((f : Function) × Vector Word f.decl.params.length) := do
  let f ← target fs name
  return ⟨f, ← arguments name f.decl.params.length (← args.mapM Operand.literal)⟩

private theorem read_literals (xs : List Word) :
    (xs.map Fin.val).mapM Operand.literal = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one : Operand.literal x.val = .ok x := by
      simp [Operand.literal, Word.ofNat?, x.isLt]
    simp [List.mapM_cons, one, ih, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Looking up the declaration once suffices for every well-sized vector
    of word arguments. This includes zero arguments and the full word range. -/
theorem resolve_of_find {fs : List Function} {name : String}
    (f : Function) (found : fs.find? (·.decl.name == name) = some f)
    (xs : Vector Word f.decl.params.length) :
    resolve fs name (xs.toList.map Fin.val) = .ok ⟨f, xs⟩ := by
  have get : target fs name = .ok f := by simp [target, found, Pure.pure, Except.pure]
  have pack : arguments name f.decl.params.length xs.toList = .ok xs := by
    simp [Elaborated.arguments, Pure.pure, Except.pure, Vector.toArray_toList]
  simp only [resolve, get, read_literals, pack, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def inject (k : Nat) (a : Port) (tag : String) : (p : Port) → Except String (Elaborated k a p)
  | .choice _ label b rest => do
    if tag == label then
      let ⟨eq⟩ ← expect a b
      return eq.symm ▸ .proved Responsive.left (some .left)
    return (← inject k a tag rest).seq (.proved Responsive.right (some .right))
  | _ => .error s!"unknown constructor '{tag}'"

namespace Checker

def payload (tag : String) : Port → Except String Port
  | .choice _ name a rest => if tag == name then .ok a else payload tag rest
  | _ => .error s!"unexpected match arm '{tag}'"

structure Arm (k : Nat) where
  tag : String
  input : Port
  output : Port
  body : Stages k input output

/-- Assemble alternatives in declaration order. Each branch receives only
    its own payload, and the join requires a common nominal result. -/
def dispatch (arms : List (Arm k)) (out : Port) :
    (p : Port) → Except String (Stages k p out)
  | .choice _ label a rest => do
    let some arm := arms.find? (·.tag == label) | throw s!"missing match arm '{label}'"
    let ⟨hin⟩ ← expect arm.input a
    let ⟨hout⟩ ← expect arm.output out
    let body : Stages k a out := hin ▸ hout ▸ arm.body
    return Stages.branch body (← dispatch arms out rest)
  | .void => .ok (.last (.proved Responsive.absurd (some .absurd)))
  | _ => .error "expected a sum type"

private def route {k : Nat} {a b : Port} (step : Routing k a b) : Elaborated k a b :=
  .proved step.val.property (some ⟨.const 0, .const 0, step.property⟩)

/-- A side match distributes the sibling into every arm. The selected
    type still controls visibility, even under several layers of pairs. -/
def prepareMatch (ts : TypeEnv) (origin : String) (k : Nat) (a : Port)
    (side : Option Bool) : Except String (Result k a) := do
  match side, h : a with
  | none, p =>
    ts.checkMatch origin p.name
    return ⟨p, h.symm ▸ (.proved Responsive.skip (some .skip) : Elaborated k p p)⟩
  | some false, .pair left right =>
    ts.checkMatch origin left.name
    let step ← Code.routeFirst (k := k) left right
    return ⟨left.distribute right false, h.symm ▸ route step⟩
  | some true, .pair left right =>
    ts.checkMatch origin right.name
    let step ← Code.routeSecond (k := k) right left
    return ⟨right.distribute left true, h.symm ▸ route step⟩
  | some _, _ => throw "a side match requires a pair of owners"

private def checkLocalWord (params : List String) (name : String) : Except String Unit := do
  if params.contains name then throw s!"duplicate word '{name}'"

/-- Consecutive opposite focuses have disjoint inputs. Normalize their
    roles, never their execution order. Both focus ticks remain charged. -/
private def consecutive (x y : Port) (reverse : Bool)
    (first : Result k (if reverse then y else x))
    (second : Result k (if reverse then x else y)) : Result k (.pair x y) := by
  cases reverse
  · exact ⟨.pair first.1 second.1, Elaborated.together (first.2.charge 0) (second.2.charge 0)⟩
  · let pair := Elaborated.together (first.2.charge 0) (second.2.charge 0)
    exact ⟨.pair second.1 first.1, (Elaborated.proved (a := .pair x y) (b := .pair y x) Responsive.swap (some .swap)).seq (pair.seq (.proved Responsive.swap (some .swap)))⟩

/-- A linked caller can reuse a proof about this exact body. The estimate
    is private to this compilation and never part of a replacement contract. -/
structure Checked where
  fn : Function
  estimate : Option (Potential.Estimate fn.body)

/-- Keep a second checked derivation available to linked callers. A
    contract call always uses the original published interface. -/
structure Derivations where
  primary : Checked
  byCapacity : Thunk Checked

def Derivations.select (d : Derivations) (mode : CallMode)
    (bound : Code.ExtentBound) : Checked :=
  match mode, bound with
  | .linked, .capacity => d.byCapacity.get
  | _, _ => d.primary

/-- Track which locals will lose their bound at scope exit. This guides
    selection between proven upper bounds, never the runtime calculation. -/
structure Scope where
  origin : String
  params : List String
  fullRange : Fin params.length → Bool
  extentBound : Code.ExtentBound

def Scope.uninformative (f : Scope) : Operand f.params.length → Bool
  | .lit w => w.val == radix - 1
  | .param i => f.fullRange i

def Scope.bind (f : Scope) (name : String) (wide : Bool) : Scope :=
  ⟨f.origin, name :: f.params, atExtended wide f.fullRange, f.extentBound⟩

/-- A word test sends the same owner down either path. This internal
    sum is consumed immediately by the ordinary branch combinator. -/
abbrev TestResult (a : Port) := Port.choice "test" "zero" a a

def testWord (a : Port) (op : Operand k) :
    Elaborated k a (TestResult a) :=
  ⟨Code.testZero op, _, Ready.testZero op, some (.testZero op)⟩

/-- A helper result has the whole word range. Compile the arguments
    against the same count and ownership rules as other locals. -/
private def timedLocal (f : Scope) (a : Port) (expr : Expr) :
    Except String (Vector Word f.params.length → a.El → Timed Word expr.cost) := do
  let run ← expr.timed (ρ := Vector Word f.params.length × a.El) fun e => do
    let v ← LocalWord.compile f.params a e f.uninformative
    return fun (xs, x) => v.read xs x
  return fun xs x => run (xs, x)

private def bindTimed (read : Vector Word k → a.El → Timed Word cost)
    (body : Elaborated (k+1) a b) : Elaborated k a b :=
  body.bindTimed cost read

/-- Keep the single-tick instruction and its flow facts for operand
    tests. For a computed predicate, bind a temporary only inside the
    test. Its zero exit corresponds to the false arm. -/
def condition (f : Scope) (a : Port) (expr : Expr) :
    Except String (Elaborated f.params.length a (TestResult a) × Bool) := do
  let operand : Expr → Option OwnArg
    | .lit n => some (.lit n)
    | .var name => some (.var name)
    | _ => none
  let (value, onZero) := match expr with
    | .compare .eq e (.lit 0) | .compare .eq (.lit 0) e => (operand e, true)
    | .compare .ne e (.lit 0) | .compare .ne (.lit 0) e => (operand e, false)
    | _ => (operand expr, false)
  if let some arg := value then
    return (testWord a (← Operand.compile f.params arg), onZero)
  if expr.variableCost then
    return (bindTimed (← timedLocal f a expr) (testWord a (.param ⟨0, by omega⟩)), false)
  let v ← LocalWord.compile f.params a expr f.uninformative
  return (v.bind f.extentBound expr.cost (testWord a (.param ⟨0, by omega⟩)), false)

end Checker

open Checker

private def publicExit (ts : TypeEnv) (out : Port) (tag : String) : Except String (List Bool) := do
  unless ts.publicExits out do throw s!"'{out.name}.{tag}' is not a public exit"
  let some (_, bs) := out.alternatives.find? (·.1 == tag)
    | throw s!"unknown exit '{out.name}.{tag}'"
  return bs

private def checkCondition (ts : TypeEnv) (out : Port) (names : List String)
    (flow : Flow names.length) (claim : ExitClaim) : Except String (ExitFact flow) := do
  let bs ← publicExit ts out claim.exitTag
  let value ← Operand.compile names (.var claim.param)
  if (flow.toTag bs).edges.isEmpty then throw "word condition requires a reachable exit"
  ExitFact.check flow claim.exitTag bs value claim.positive

private def fieldNames (fields : List Bool) :=
  fields.map fun b => if b then "second" else "first"

/-- Resolve a public claim in this implementation's representation.
    The same resolver is used at declarations, checkpoints and opaque links. -/
def TypeEnv.measureGoal (ts : TypeEnv) (input : Option Port) (out : Port) (names : List String)
    (claim : MeasureClaim) : Except String (MeasureGoal names.length) := do
  let (bs, root) ← match claim.exitTag with
    | none => pure ([], out)
    | some tag => pure (← publicExit ts out tag, ← payload tag out)
  let path ← ts.projection root claim.path claim.target
  let (floor, rhs) ← match claim.source with
    | .word value => do
      let op ← Operand.compile names value
      let text := match op with
        | .lit n => toString n.val
        | .param i => names[i.val]
      pure (MeasureFloor.word op, text)
    | .input fields name => do
      let some input := input | throw "a checkpoint needs a word or literal bound, use input projections in the function contract"
      let source ← ts.projection input fields name
      pure (MeasureFloor.input source, String.intercalate "." (["input"] ++ fieldNames fields ++ [name]))
  let label := if claim.target == "spare" then "spare" else "measure " ++ claim.target
  let loc := if claim.path.isEmpty then "" else " " ++ String.intercalate "." (fieldNames claim.path)
  return { statement := s!"{label}{loc} >= {rhs}", claim := ⟨bs, path, floor⟩ }

private def checkMeasure (ts : TypeEnv) (input out : Port) (names : List String)
    (flow : Flow names.length) (claim : MeasureClaim) : Except String (MeasureProof flow) := do
  let goal ← ts.measureGoal (some input) out names claim
  if (flow.toTag goal.claim.prefixTags).edges.isEmpty then
    throw (if claim.target == "spare" then "spare requires a reachable exit" else "measure requires a reachable exit")
  MeasureProof.check flow claim.exitTag goal.statement goal.claim

namespace Checker

def compileBlock (arrays : Borrow.Table) (ts : TypeEnv) (fs : List Derivations) (f : Scope)
    (a : Port) (body : List OwnStmt) (sites : List OwnSite) :
    Except String (Stages.Result f.params.length a) := Except.mapError (OwnSite.locate sites) do
  if let .focus right leftBlock :: .focus other rightBlock :: rest := body then
    if right != other then
      match eq : a with
      | .pair x y =>
        let l ← compileBlock arrays ts fs f (if right then y else x) leftBlock (OwnSite.child sites 0)
        let r ← compileBlock arrays ts fs f (if right then x else y) rightBlock (OwnSite.child sites.tail 0)
        let ⟨b, step⟩ := consecutive x y right ⟨l.1, (← l.2.finish)⟩ ⟨r.1, (← r.2.finish)⟩
        let ⟨c, tail⟩ ← compileBlock arrays ts fs f b rest sites.tail.tail
        let result := tail.prepend step
        result.checkHead
        return ⟨c, eq.symm ▸ result⟩
      | _ => throw "first and second require a pair of owners"
  let stmt :: tail := body | return ⟨a, .last (.proved Responsive.skip (some .skip))⟩
  let continueWith (first : Stages.Result f.params.length a) : Except String (Stages.Result f.params.length a) := do
    let ⟨b, step⟩ := first
    let ⟨c, rest⟩ ← compileBlock arrays ts fs f b tail sites.tail
    let result := step.seq rest
    result.checkHead
    return ⟨c, result⟩
  let finish (step : Result f.params.length a) := continueWith ⟨step.1, .last step.2⟩
  match stmt with
    | .owners line shape =>
      let _ ← (Pattern.checkAs .slots a shape).mapError (atLine line "owners")
      unless shape.names.Nodup do throw (atLine line "owners" "duplicate owner label")
      for name in shape.names do
        if ["first", "second", "self"].contains name then
          throw (atLine line "owners" s!"reserved owner label '{name}'")
      compileBlock arrays ts fs f a tail sites.tail
    | .checkpoint line claim =>
      let goals ← claim.toList.mapM fun c => do
        let goal ← (ts.measureGoal none a f.params c).mapError fun msg =>
          SourceLocation.addContext { line } s!"checkpoint: {msg}"
        return { goal with line }
      let ⟨b, rest⟩ ← compileBlock arrays ts fs f a tail sites.tail
      return ⟨b, .cut (.proved Responsive.skip (some .skip)) goals rest⟩
    | .save value =>
      finish ⟨.pair .cell a, Elaborated.save (← Operand.compile f.params value)⟩
    | .take name =>
      checkLocalWord f.params name
      match h : a with
      | .pair .cell inner =>
        let ⟨dest, code⟩ ← compileBlock arrays ts fs (f.bind name true) inner tail sites.tail
        let inner ← code.finish
        return ⟨dest, h.symm ▸ .last (inner.map (Code.takeWord inner.code) Ready.takeWord)⟩
      | _ => throw "take requires a leading cell paired with an owner"
    | .word name expr =>
      checkLocalWord f.params name
      if expr.variableCost then
        let read ← timedLocal f a expr
        let ⟨b, code⟩ ← compileBlock arrays ts fs (f.bind name true) a tail sites.tail
        return ⟨b, .last (bindTimed (fun xs x => (read xs x).add 1) (← code.finish))⟩
      let value ← LocalWord.compile f.params a expr f.uninformative
      let inner := f.bind name (f.uninformative value.cap)
      let ⟨b, code⟩ ← compileBlock arrays ts fs inner a tail sites.tail
      return ⟨b, .last (value.bind f.extentBound (expr.cost + 1) (← code.finish))⟩
    | .branch expr yes no =>
      let (test, onZero) ← condition f a expr
      let ⟨b, l⟩ ← compileBlock arrays ts fs f a yes (OwnSite.child sites 0)
      let ⟨c, r⟩ ← compileBlock arrays ts fs f a no (OwnSite.child sites 1)
      let ⟨eq⟩ ← expect c b
      let r : Stages f.params.length a b := eq ▸ r
      let arms : Stages f.params.length (TestResult a) b :=
        if onZero then l.branch r else r.branch l
      continueWith ⟨b, (arms.prepend test).charge⟩
    | .scratch block refused =>
      let ⟨b, fallback⟩ ← compileBlock arrays ts fs f a refused (OwnSite.child sites 1)
      let ⟨c, code⟩ ← compileBlock arrays ts fs f (.pair .array a) block (OwnSite.child sites 0)
      let ⟨eq⟩ ← expect c (.pair .array b)
      let code : Elaborated f.params.length (.pair .array a) (.pair .array b) := eq ▸ (← code.finish)
      let fallback ← fallback.finish
      finish ⟨b, code.combine fallback (Code.reclaim (Code.scratch code.code fallback.code))
        (fun h r => (h.scratch r).reclaim)⟩
    | .commit values =>
      let ⟨eq⟩ ← expect a .array
      if values.isEmpty then throw "commit requires at least one field"
      let args ← values.mapM (Operand.compile f.params)
      finish ⟨patchResult, eq.symm ▸ .proved (Responsive.patch args)⟩
    | .start => do
      let ⟨eq⟩ ← expect a .array
      finish ⟨opening, eq.symm ▸ .proved Responsive.start⟩
    | .advance item edit => do
      let ⟨eq⟩ ← expect a .walk
      let formula ← compileEdit f.params item edit
      finish ⟨progress, eq.symm ▸ .proved (Responsive.advance formula)⟩
    | .reserve n => do
      let ⟨eq⟩ ← expect a .array
      let w ← Operand.compile f.params n
      finish ⟨reservation, eq.symm ▸ .proved (Responsive.reserve w) (some (.reserve w))⟩
    | .trim n side => do
      let ⟨eq⟩ ← expect a .array
      finish ⟨patchResult, eq.symm ▸ .proved (Responsive.trim (← Operand.compile f.params n) side f.extentBound)⟩
    | .fill x => do
      let ⟨eq⟩ ← expect a .pending
      let value ← Operand.compile f.params x
      finish ⟨.array, eq.symm ▸ .proved (Responsive.fill value) (some (.fill value))⟩
    | .cancel => do
      if eq : a = .walk then
        finish ⟨.array, eq.symm ▸ .proved Responsive.cancelWalk⟩
      else
        let ⟨eq⟩ ← expect a .pending
        finish ⟨.array, eq.symm ▸ .proved Responsive.cancel (some .cancel)⟩
    | .wrap name tag => do
      let p ← ts.wrapTarget f.origin name
      finish ⟨p, (← inject f.params.length a tag p).charge 0⟩
    | .reorder source target => do
      let ⟨out, code⟩ ← Code.routeOwners f.params.length a source target
      finish ⟨out, (route code).charge 0⟩
    | .borrow name args => Elaborated.loan arrays a f.params name args f.extentBound >>= finish
    | .borrowInto path name args dest => do
      checkLocalWord f.params dest
      let bindLoan ← Elaborated.wordLoan arrays a f.params path name args false f.extentBound
      let ⟨b, code⟩ ← compileBlock arrays ts fs (f.bind dest true) a tail sites.tail
      return ⟨b, .last (bindLoan b (← code.finish) ())⟩
    | .borrowThen path name args dest yes no => do
      checkLocalWord f.params dest
      let bindLoan ← Elaborated.wordLoan arrays a f.params path name args true f.extentBound
      let ⟨b, accepted⟩ ← compileBlock arrays ts fs (f.bind dest true) a yes (OwnSite.child sites 0)
      let ⟨c, refused⟩ ← compileBlock arrays ts fs f a no (OwnSite.child sites 1)
      let ⟨eq⟩ ← expect c b
      finish ⟨b, bindLoan b (← accepted.finish) (eq ▸ (← refused.finish))⟩
    | .call mode name args => do
      let some d := fs.find? (·.primary.fn.decl.name == name)
        | throw s!"unknown ownership function '{name}'"
      let selected := d.select mode f.extentBound
      let g := selected.fn
      let ⟨eq⟩ ← expect a g.input
      let getters ← arguments name g.decl.params.length (← args.mapM (Operand.compile f.params))
      let code : Elaborated f.params.length g.input g.output ← match mode with
        | .linked => pure (Elaborated.linked g getters selected.estimate)
        | .contract => do
          let ⟨spec, proof⟩ ← g.interface (ts.publicExits g.output)
          pure (Elaborated.contract g spec proof getters)
      finish ⟨g.output, eq.symm ▸ code⟩
    | .focus right block => do
      match eq : a with
      | .pair x y =>
        if right then
          let ⟨out, code⟩ ← compileBlock arrays ts fs f y block (OwnSite.child sites 0)
          let code ← code.finish
          finish ⟨.pair x out, eq.symm ▸ (code.second x).charge 0⟩
        else
          let ⟨out, code⟩ ← compileBlock arrays ts fs f x block (OwnSite.child sites 0)
          let code ← code.finish
          finish ⟨.pair out y, eq.symm ▸ (code.first y).charge 0⟩
      | _ => throw "first and second require a pair of owners"
    | .cases side arms => do
      let ⟨row, prepare⟩ ← prepareMatch ts f.origin f.params.length a side
      unless (arms.map Prod.fst).Nodup do throw "duplicate match arm"
      let mut compiled := []
      for _h : arm in arms do
        let input ← payload arm.1 row
        let ⟨output, code⟩ ← compileBlock arrays ts fs f input arm.2 (OwnSite.child sites compiled.length)
        compiled := (Arm.mk arm.1 input output code) :: compiled
      let top :: _ := compiled | throw "empty match"
      continueWith ⟨top.output, ((← dispatch compiled top.output row).prepend prepare).charge⟩
termination_by sizeOf body
decreasing_by
  all_goals first | (simp <;> omega) | skip
  · have := List.sizeOf_lt_of_mem _h
    cases arm
    simp_all
    omega

def elaborate (arrays : Borrow.Table) (ts : TypeEnv) (fs : List Derivations)
    (f : OwnFn) (bound : Code.ExtentBound) : Except String Checked := do
  unless f.params.Nodup do throw "duplicate word parameter"
  let a ← ts.resolveShape f.input
  let b ← ts.resolveShape f.output
  let ⟨result, code⟩ ← compileBlock arrays ts fs ⟨f.origin, f.params, (fun _ => false), bound⟩ a f.body f.sites
  let ⟨eq⟩ ← (expect result b).mapError (OwnSite.locate f.sites.reverse)
  let result : Elaborated f.params.length a b := eq ▸ (← code.finish)
  let body := result.code
  let ⟨progress, progress_ok⟩ ← result.checkProgress f.params f.progress
  let ⟨amortized, amortized_ok⟩ ← result.checkAmortized f.params f.amortized
  let certificates ← Certificate.checkAll f.params (body.flow.charge 1) f.hints
  let measures ← f.measures.mapM (checkMeasure ts a b f.params (body.flow.charge 1))
  let conditions ← f.conditions.mapM (checkCondition ts b f.params (body.flow.charge 1))
  unless (f.exitBudgets.map Prod.fst).Nodup do throw "duplicate budget for the same exit"
  let budgets ← f.exitBudgets.mapM fun (tag, caps) => do
    let bs ← publicExit ts b tag
    if ((body.flow.charge 1).toTag bs).edges.isEmpty then throw "budget requires a reachable exit"
    (CheckedBudget.check f.params (body.flow.charge 1) tag bs caps).mapError
      fun err => s!"on {tag}: {err}"
  let alt := Potential.alternative (result.charge 1).estimate
  return ⟨⟨f, a, b, body, result.requiredSpace, result.ready, progress, progress_ok,
    certificates, measures, conditions, budgets, amortized, amortized_ok, alt.val, alt.property⟩, result.estimate⟩

/-- Prefer the existing width price. If a caller cannot establish its
    budget, try capacity and the original word ceiling throughout its linked dependencies. Each
    alternative is checked against the helper's own promises and shared
    across callers. Keep the first diagnostic if neither proof works. -/
def choose (f : OwnFn) (build : Code.ExtentBound → Except String Checked) :
    Except String Derivations := do
  match build .width with
  | .ok impl =>
    return ⟨impl, Thunk.mk fun _ => (build .capacity).toOption.getD impl⟩
  | .error err =>
    if !f.hints.isEmpty || !f.exitBudgets.isEmpty || f.progress.isSome || f.amortized.isSome then
      if let .ok impl := build .capacity then return ⟨impl, Thunk.pure impl⟩
    throw err

def checkNext (arrays : Borrow.Table) (ts : TypeEnv) (previous : List Derivations) (f : OwnFn) :
    Except String (List Derivations) := do
  let impl ← (choose f (elaborate arrays ts previous f)).mapError fun msg => f.source.addContext s!"in {f.name}: {msg}"
  return impl :: previous

end Checker

def compile (types : List LinearType) (owners : List OwnFn) (arrays : Borrow.Table := {}) :
    Except String (List Function) := do
  let ts ← TypeEnv.build types
  unless (owners.map OwnFn.name).Nodup do throw "duplicate ownership function"
  let blocked := fun (f : OwnFn) (bad : List String) =>
    (f.body.flatMap OwnStmt.references).any fun
      | .owner _ name => bad.contains name
      | _ => false
  let fs ← checkDeclarations [] owners OwnFn.name blocked (checkNext arrays ts)
  return fs.reverse.map (·.primary.fn)

end V.Linear
