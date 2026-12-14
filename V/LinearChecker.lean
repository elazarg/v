import V.LinearElaboration
import V.LinearDistribute
import V.LinearReorder
import V.LinearCount
import V.LoanPrice

namespace V.Linear
open V.Linear.Code (Responsive)

private structure Types where
  ports : List Port := primitives
  decls : List LinearType := []

private def Types.lookup (ts : Types) (name : String) : Except String Port :=
  match ts.ports.find? (·.name == name) with
  | some p => .ok p
  | none => .error s!"unknown linear type '{name}'"

private def Types.resolveShape (ts : Types) : OwnShape → Except String Port
  | .name name => ts.lookup name
  | .pair left right => return .pair (← ts.resolveShape left) (← ts.resolveShape right)

private def Types.checkAccess (ts : Types) (origin name : String) (matching : Bool) :
    Except String Unit := do
  if let some d := ts.decls.find? (·.name == name) then
    unless d.origin == origin || (matching && d.publicCases) do
      throw s!"constructors of '{name}' are private to its defining module"

private def component (root : Port) (path : List Bool) (what : String) : Except String Port := do
  let mut owner := root
  for right in path do
    let .pair a b := owner | throw s!"{what} path requires a pair of owners"
    owner := if right then b else a
  return owner

/-- A definition projects an existing resource from a private payload.
    Validate every declaration even when no function mentions its name. -/
private def checkMeasures (d : LinearType) (root : Port) : Except String Unit := do
  if d.measures.isEmpty then return
  unless (d.measures.map MeasureDecl.name).Nodup do
    throw s!"duplicate measure in '{d.name}'"
  unless (d.measures.map MeasureDecl.path).Nodup do
    throw s!"duplicate measure projection in '{d.name}'"
  let .choice _ _ payload .void := root
    | throw "measures require a single private constructor"
  if d.publicCases then throw "measures require a single private constructor"
  for m in d.measures do
    if m.name == "spare" then throw "'spare' is reserved for arrays"
    let leaf ← component payload m.path "measure"
    match m.source with
    | "spare" => unless leaf = .array do throw "spare measure requires an array"
    | "reserved" => unless leaf = .pending do throw "reserved measure requires a pending reservation"
    | _ => throw s!"unknown measure source '{m.source}'"

/-- Resolve only against the selected nominal type. No constructor or
    payload path is available in a client clause. -/
private def Types.projection (ts : Types) (root : Port) (fields : List Bool) (name : String) :
    Except String MeasurePath := do
  let owner ← component root fields (if name == "spare" then "spare" else "measure")
  let path := fields.map MeasureStep.field
  if name == "spare" then
    unless owner = .array do throw "spare requires an array at the selected component"
    return path
  let some d := ts.decls.find? (·.name == owner.name)
    | throw s!"'{owner.name}' has no measure '{name}'"
  let some m := d.measures.find? (·.name == name)
    | throw s!"'{owner.name}' has no measure '{name}'"
  return path ++ [.unwrap] ++ m.path.map MeasureStep.field

private def elaborateTypes (decls : List LinearType) : Except String Types := do
  let mut ts : Types := {}
  for d in decls do
    if ts.ports.any (·.name == d.name) then throw s!"duplicate linear type '{d.name}'"
    if d.cases.isEmpty then throw s!"linear type '{d.name}' has no constructors"
    unless (d.cases.map Prod.fst).Nodup do throw s!"duplicate constructor in '{d.name}'"
    let mut row := Port.void
    for (tag, name) in d.cases.reverse do
      row := .choice d.name tag (← ts.resolveShape name) row
    checkMeasures d row
    ts := ⟨row :: ts.ports, d :: ts.decls⟩
  return ts

private def arguments (name : String) (arity : Nat) (args : List α) :
    Except String (Vector α arity) := do
  if h : args.toArray.size = arity then return ⟨args.toArray, h⟩
  else throw s!"'{name}' expects {arity} word arguments, got {args.length}"

private def target (fs : List Function) (name : String) : Except String Function := do
  let some f := fs.find? (·.decl.name == name) | throw s!"unknown ownership function '{name}'"
  return f

def resolve (fs : List Function) (name : String) (args : List Nat) :
    Except String ((f : Function) × Vector Word f.decl.params.length) := do
  let f ← target fs name
  return ⟨f, ← arguments name f.decl.params.length (← args.mapM Operand.literal)⟩

private def expect (actual expected : Port) : Except String (PLift (actual = expected)) :=
  if h : actual = expected then .ok ⟨h⟩
  else .error s!"expected '{expected.name}', found '{actual.name}'"

private def inject (k : Nat) (a : Port) (tag : String) : (p : Port) → Except String (Elaborated k a p)
  | .choice _ label b rest => do
    if tag == label then
      let ⟨eq⟩ ← expect a b
      return eq.symm ▸ .proved Responsive.left
    return (← inject k a tag rest).seq (.proved Responsive.right)
  | _ => .error s!"unknown constructor '{tag}'"

private def payload (tag : String) : Port → Except String Port
  | .choice _ name a rest => if tag == name then .ok a else payload tag rest
  | _ => .error s!"unexpected match arm '{tag}'"

private structure Arm (k : Nat) where
  tag : String
  input : Port
  output : Port
  body : Elaborated k input output

/-- Assemble alternatives in declaration order. Each branch receives only
    its own payload, and the join requires a common nominal result. -/
private def dispatch (arms : List (Arm k)) (out : Port) :
    (p : Port) → Except String (Elaborated k p out)
  | .choice _ label a rest => do
    let some arm := arms.find? (·.tag == label) | throw s!"missing match arm '{label}'"
    let ⟨hin⟩ ← expect arm.input a
    let ⟨hout⟩ ← expect arm.output out
    let body : Elaborated k a out := hin ▸ hout ▸ arm.body
    return Elaborated.branch body (← dispatch arms out rest)
  | .void => .ok (.proved Responsive.absurd)
  | _ => .error "expected a sum type"

private abbrev Result (k : Nat) (a : Port) := (b : Port) × Elaborated k a b

/-- A side match distributes the sibling into every arm. The selected
    type still controls visibility, even under several layers of pairs. -/
private def prepareMatch (ts : Types) (origin : String) (k : Nat) (a : Port)
    (side : Option Bool) : Except String (Result k a) := do
  match side, h : a with
  | none, p =>
    ts.checkAccess origin p.name true
    return ⟨p, h.symm ▸ (.proved Responsive.skip : Elaborated k p p)⟩
  | some false, .pair left right =>
    ts.checkAccess origin left.name true
    let step ← Code.distributeFirst (k := k) left right
    return ⟨left.distribute right false, h.symm ▸ .ofTotal step⟩
  | some true, .pair left right =>
    ts.checkAccess origin right.name true
    let step ← Code.distributeSecond (k := k) right left
    return ⟨right.distribute left true, h.symm ▸ .ofTotal step⟩
  | some _, _ => throw "a side match requires a pair of owners"

private def loanOperands (params : List String) (name : String) (args : List OwnArg)
    (arity : Nat) : Except String (Vector (Operand params.length) arity) := do
  arguments name arity (← args.mapM (Operand.compile params))

private def priceLoan (k : Nat) (name : String) (c : Cost) :=
  (loanPrice k c).mapError fun msg => s!"borrowing '{name}': {msg}"

/-- Symbolic flow carries a single debit expression. Prefer the estimate
    with less dependence on the array length. Concrete gates can use both. -/
private def priceFixed (name : String) (p : Borrow.Tail j false r) (args : Vector (Operand k) j) :
    Except String {cost : Time k // ∀ n xs, p.quote n (args.map (Operand.read xs)) ≤ cost.eval n xs} := do
  let ⟨general, paid⟩ ← priceLoan k name p.bound
  match h : p.wordBound with
  | none => pure ()
  | some candidate =>
    let other := candidate.val.pass args
    if other.linear.cap < general.linear.cap then
      return ⟨other, fun n xs => by
        simp only [other, Time.eval_pass, Borrow.Tail.quote]
        rw [h]
        exact Nat.min_le_right _ _⟩
  return ⟨general, fun n xs => Nat.le_trans (p.quote_le n _) (paid n xs)⟩

/-- Array bodies are linked first. This one-way dependency lets a loan
    call a local helper without allowing a callback into an owned context. -/
private def loan (arrays : Borrow.Table) (a : Port) (params : List String) (name : String)
    (args : List OwnArg) : Except String (Result params.length a) := do
  let operands := loanOperands params name args
  let priceFor := priceLoan params.length name
  if let some g := arrays.functions.find? (·.decl.name == name) then
    let ⟨eq⟩ ← expect a .array
    let words ← operands g.decl.params.length
    match g.impl with
    | .fixed p =>
      let ⟨price, sound⟩ ← priceFixed name p words
      return ⟨.array, eq.symm ▸ .proved (Responsive.borrowFixed p words price sound)⟩
    | .growing p =>
      let ⟨price, sound⟩ ← priceFor p.bound
      return ⟨arrayLoanResult, eq.symm ▸ .proved (Responsive.borrowGrowing p words price sound)⟩
  let some g := arrays.streams.find? (·.decl.name == name)
    | throw s!"unknown array function '{name}'"
  if let some cert := g.commit then
    unless g.decl.inputs.length == 2 do throw s!"commit '{name}' requires two readers"
    let ⟨eq⟩ ← expect a reportInput
    let words ← operands g.decl.params.length
    let ⟨price, sound⟩ ← priceFor g.bound
    return ⟨commitResult, eq.symm ▸ .proved (Responsive.borrowCommit g cert words price sound)⟩
  unless g.decl.inputs.length == 1 do
    throw s!"borrowing '{name}' requires one shared input or an unguarded two-reader cursor ending in commit"
  let ⟨eq⟩ ← expect a (.pair .array .array)
  let words ← operands g.decl.params.length
  let checked : { cert // g.admission = some cert } ← match h : g.admission with
    | some cert => pure ⟨cert, h⟩
    | none => throw s!"borrowing '{name}' requires a single preallocation before edits"
  if form : g.markers = 0 ∧ g.emits = [1] then
    let ⟨price, sound⟩ ← priceFor g.bound
    let ok := Responsive.borrowStream g checked.val checked.property form.1 form.2 words price sound
    return ⟨loanResult, eq.symm ▸ .proved ok⟩
  throw s!"borrowing '{name}' requires at most one new word per input and no extra output"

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
    exact ⟨.pair second.1 first.1, (Elaborated.proved (a := .pair x y) (b := .pair y x) Responsive.swap).seq (pair.seq (.proved Responsive.swap))⟩

/-- Track which locals will lose their bound at scope exit. This guides
    selection between proven upper bounds, never the runtime calculation. -/
private structure Scope where
  origin : String
  params : List String
  fullRange : Fin params.length → Bool

private def Scope.uninformative (f : Scope) : Operand f.params.length → Bool
  | .lit w => w.val == radix - 1
  | .param i => f.fullRange i

private def Scope.bind (f : Scope) (name : String) (wide : Bool) : Scope :=
  ⟨f.origin, name :: f.params, Fin.cases wide f.fullRange⟩

private def compileBlock (arrays : Borrow.Table) (ts : Types) (fs : List Function) (f : Scope)
    (a : Port) (body : List OwnStmt) : Except String (Result f.params.length a) := do
  if let .focus right leftBlock :: .focus other rightBlock :: rest := body then
    if right != other then
      match eq : a with
      | .pair x y =>
        let l ← compileBlock arrays ts fs f (if right then y else x) leftBlock
        let r ← compileBlock arrays ts fs f (if right then x else y) rightBlock
        let ⟨b, step⟩ := consecutive x y right l r
        let ⟨c, tail⟩ ← compileBlock arrays ts fs f b rest
        return ⟨c, eq.symm ▸ step.seq tail⟩
      | _ => throw "first and second require a pair of owners"
  let stmt :: tail := body | return ⟨a, .proved Responsive.skip⟩
  let finish (first : Result f.params.length a) : Except String (Result f.params.length a) := do
    let ⟨b, step⟩ := first
    let ⟨c, rest⟩ ← compileBlock arrays ts fs f b tail
    return ⟨c, step.seq rest⟩
  match stmt with
    | .save value =>
      finish ⟨.pair .cell a, Elaborated.save (← Operand.compile f.params value)⟩
    | .take name =>
      checkLocalWord f.params name
      match h : a with
      | .pair .cell inner =>
        let ⟨dest, code⟩ ← compileBlock arrays ts fs (f.bind name true) inner tail
        return ⟨dest, h.symm ▸ code.map (Code.takeWord code.code) Responsive.takeWord⟩
      | _ => throw "take requires a leading cell paired with an owner"
    | .word name expr =>
      checkLocalWord f.params name
      let value ← LocalWord.compile f.params a expr f.uninformative
      let inner := f.bind name (f.uninformative value.cap)
      let ⟨b, code⟩ ← compileBlock arrays ts fs inner a tail
      return ⟨b, code.map (Code.bindRange value.read value.cap value.bound (expr.cost + 1)
        code.code value.floor value.lower) Responsive.bindRange⟩
    | .ifZero arg yes no =>
      let op ← Operand.compile f.params arg
      let ⟨b, l⟩ ← compileBlock arrays ts fs f a yes
      let ⟨c, r⟩ ← compileBlock arrays ts fs f a no
      let ⟨eq⟩ ← expect c b
      let r : Elaborated f.params.length a b := eq ▸ r
      finish ⟨b, l.combine r (Code.ifZero op l.code r.code) Responsive.ifZero⟩
    | .scratch block refused =>
      let ⟨b, fallback⟩ ← compileBlock arrays ts fs f a refused
      let ⟨c, code⟩ ← compileBlock arrays ts fs f (.pair .array a) block
      let ⟨eq⟩ ← expect c (.pair .array b)
      let code : Elaborated f.params.length (.pair .array a) (.pair .array b) := eq ▸ code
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
      finish ⟨reservation, eq.symm ▸ .proved (Responsive.reserve (← Operand.compile f.params n))⟩
    | .trim n => do
      let ⟨eq⟩ ← expect a .array
      finish ⟨patchResult, eq.symm ▸ .proved (Responsive.trim (← Operand.compile f.params n))⟩
    | .fill x => do
      let ⟨eq⟩ ← expect a .pending
      finish ⟨.array, eq.symm ▸ .proved (Responsive.fill (← Operand.compile f.params x))⟩
    | .cancel => do
      if eq : a = .walk then
        finish ⟨.array, eq.symm ▸ .proved Responsive.cancelWalk⟩
      else
        let ⟨eq⟩ ← expect a .pending
        finish ⟨.array, eq.symm ▸ .proved Responsive.cancel⟩
    | .wrap name tag => do
      let p ← ts.lookup name
      ts.checkAccess f.origin name false
      if name == "reservation" then throw "use reserve to construct a reservation"
      if name == "opening" then throw "use start to construct an opening"
      if name == "progress" then throw "use advance to construct progress"
      if name == loanResult.name || name == arrayLoanResult.name then throw "use borrow to construct a loan"
      if name == "commit" then throw "use borrow to construct a commit"
      if name == "patch" then throw "use commit(...) or trim to construct a patch"
      finish ⟨p, (← inject f.params.length a tag p).charge 0⟩
    | .reorder source target => do
      let ⟨out, code⟩ ← Code.reorder f.params.length a source target
      finish ⟨out, (Elaborated.ofTotal code).charge 0⟩
    | .borrow name args => loan arrays a f.params name args >>= finish
    | .borrowInto path name args dest => do
      checkLocalWord f.params dest
      let some g := arrays.functions.find? (·.decl.name == name) | do
        if arrays.streams.any (·.decl.name == name) then
          throw s!"borrow into requires a fixed-length array helper, '{name}' is a stream helper"
        throw s!"unknown array function '{name}'"
      let .fixed p := g.impl
        | throw s!"borrow into requires a fixed-length array helper, '{name}' may grow"
      let p : Borrow.Tail g.decl.params.length false true ←
        if returns : g.decl.returnsWord = true then pure (returns ▸ p)
        else throw s!"borrow into requires 'returns word', '{name}' does not return a word"
      let words ← loanOperands f.params name args g.decl.params.length
      let ⟨price, sound⟩ ← priceFixed name p words
      let inner := f.bind dest true
      let ⟨b, code⟩ ← compileBlock arrays ts fs inner a tail
      match ok : Code.borrowFocusedInto path p words price sound code.code with
      | .error msg => throw msg
      | .ok result => return ⟨b, code.map result fun h =>
          Responsive.borrowFocusedInto path p words price sound h ok⟩
    | .call mode name args => do
      let g ← target fs name
      let ⟨eq⟩ ← expect a g.input
      let getters ← arguments name g.decl.params.length (← args.mapM (Operand.compile f.params))
      let code : Elaborated f.params.length g.input g.output ← match mode with
        | .linked => pure (Elaborated.linked g getters)
        | .contract => do
          let ⟨spec, proof⟩ ← g.interface (g.output.publicExits ts.decls)
          pure (Elaborated.contract g spec proof getters)
      finish ⟨g.output, eq.symm ▸ code⟩
    | .focus right block => do
      match eq : a with
      | .pair x y =>
        if right then
          let ⟨out, code⟩ ← compileBlock arrays ts fs f y block
          finish ⟨.pair x out, eq.symm ▸ (code.map (Code.second (c := x) code.code) Responsive.second).charge 0⟩
        else
          let ⟨out, code⟩ ← compileBlock arrays ts fs f x block
          finish ⟨.pair out y, eq.symm ▸ (code.map (Code.first (c := y) code.code) Responsive.first).charge 0⟩
      | _ => throw "first and second require a pair of owners"
    | .cases side arms => do
      let ⟨row, prepare⟩ ← prepareMatch ts f.origin f.params.length a side
      unless (arms.map Prod.fst).Nodup do throw "duplicate match arm"
      let mut compiled := []
      for _h : arm in arms do
        let input ← payload arm.1 row
        let ⟨output, code⟩ ← compileBlock arrays ts fs f input arm.2
        compiled := (Arm.mk arm.1 input output code) :: compiled
      let top :: _ := compiled | throw "empty match"
      finish ⟨top.output, (prepare.seq (← dispatch compiled top.output row)).charge 0⟩
termination_by sizeOf body
decreasing_by
  all_goals first | (simp; omega) | skip
  · have := List.sizeOf_lt_of_mem _h
    cases arm
    simp_all
    omega

private def publicExit (ts : Types) (out : Port) (tag : String) : Except String (List Bool) := do
  unless out.publicExits ts.decls do throw s!"'{out.name}.{tag}' is not a public exit"
  let some (_, bs) := out.alternatives.find? (·.1 == tag)
    | throw s!"unknown exit '{out.name}.{tag}'"
  return bs

private def checkCondition (ts : Types) (out : Port) (names : List String)
    (flow : Flow names.length) (claim : ExitClaim) : Except String (ExitFact flow) := do
  let bs ← publicExit ts out claim.exitTag
  let value ← Operand.compile names (.var claim.param)
  if (flow.toTag bs).edges.isEmpty then throw "word condition requires a reachable exit"
  ExitFact.check flow claim.exitTag bs value claim.positive

private def fieldNames (fields : List Bool) :=
  fields.map fun b => if b then "second" else "first"

private def checkMeasure (ts : Types) (input out : Port) (names : List String)
    (flow : Flow names.length) (claim : MeasureClaim) : Except String (MeasureProof flow) := do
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
      let source ← ts.projection input fields name
      pure (MeasureFloor.input source, String.intercalate "." (["input"] ++ fieldNames fields ++ [name]))
  if (flow.toTag bs).edges.isEmpty then
    throw (if claim.target == "spare" then "spare requires a reachable exit" else "measure requires a reachable exit")
  let label := if claim.target == "spare" then "spare" else "measure " ++ claim.target
  let loc := if claim.path.isEmpty then "" else " " ++ String.intercalate "." (fieldNames claim.path)
  MeasureProof.check flow claim.exitTag s!"{label}{loc} >= {rhs}" ⟨bs, path, floor⟩

private def elaborate (arrays : Borrow.Table) (ts : Types) (fs : List Function) (f : OwnFn) : Except String Function := do
  unless f.params.Nodup do throw "duplicate word parameter"
  let a ← ts.resolveShape f.input
  let b ← ts.resolveShape f.output
  let ⟨result, code⟩ ← compileBlock arrays ts fs ⟨f.origin, f.params, fun _ => false⟩ a f.body
  let ⟨eq⟩ ← expect result b
  let result : Elaborated f.params.length a b := eq ▸ code
  let body := result.code
  let certificates ← Certificate.checkAll f.params (body.flow.charge 1) f.hints
  let measures ← f.measures.mapM (checkMeasure ts a b f.params (body.flow.charge 1))
  let conditions ← f.conditions.mapM (checkCondition ts b f.params (body.flow.charge 1))
  unless (f.exitBudgets.map Prod.fst).Nodup do throw "duplicate budget for the same exit"
  let budgets ← f.exitBudgets.mapM fun (tag, caps) => do
    let bs ← publicExit ts b tag
    if ((body.flow.charge 1).toTag bs).edges.isEmpty then throw "budget requires a reachable exit"
    (CheckedBudget.check f.params (body.flow.charge 1) tag bs caps).mapError
      fun err => s!"on {tag}: {err}"
  return ⟨f, a, b, body, result.mayRequireSpace, result.responsive, certificates, measures, conditions, budgets⟩

def compile (types : List LinearType) (owners : List OwnFn) (arrays : Borrow.Table := {}) :
    Except String (List Function) := do
  let ts ← elaborateTypes types
  unless (owners.map OwnFn.name).Nodup do throw "duplicate ownership function"
  let mut fs := []
  for f in owners do
    let impl ← (elaborate arrays ts fs f).mapError fun msg => s!"in {f.name}: {msg}"
    fs := impl :: fs
  return fs.reverse

end V.Linear
