import V.StreamBlock
import V.Limited
import V.ArrayFrame
import V.IndexedInputs
import V.ArrayControl
import V.LinearChecker
import V.OwnerPattern
import V.Continuation
import V.Batch
import V.BatchFinish
import V.Prefixes
import V.Partition
import V.Cursor
import V.StreamGuard
import V.StreamContract
import V.PoolCall

namespace V.Borrow

def fallthrough : (r : Bool) → Except String (Tail k room r)
  | false => .ok .finish
  | true => .error "word function can fall through without returning a value"

private def arguments {α : Type} (resolve : String → Except String (α → Word)) (g : Function) (args : List Expr) :
    Except String ((cost : Nat) × (α → Timed (Vector Word g.decl.params.length) cost)) := do
  let run ← Expr.timedArgs (fun e => return (← formula resolve e).read) args
  if h : args.length = g.decl.params.length then
    return ⟨Expr.argsCost args, fun vars =>
      (run vars).map fun xs => ⟨xs.val.toArray, by simp [xs.property, h]⟩⟩
  else throw s!"'{g.decl.name}' expects {g.decl.params.length} word arguments, got {args.length}"

def writeWord (read : ρ → Timed Word cost) (write : ρ → Word → ρ) (env : ρ) :
    Timed ρ (cost + 1) :=
  ((read env).map (write env)).add 1

private def itemStep (f : ArrayFn) (item : String) (r : Bool) :
    ArrayStmt → Except String (Body f.params.length r → Body f.params.length r)
  | .mac target factor carry => do
    unless target == item do
      throw s!"mac must write the current loop item '{item}', found '{target}'"
    let factorIndex ← wordIndex f factor
    let carryIndex ← wordIndex f carry
    if factorIndex == carryIndex then
      throw "mac factor and carry must be distinct word parameters"
    return .mac factorIndex carryIndex
  | .set name expr => do
    let v ← timedFormula (loopWord f item) expr
    if name == item then
      return .assignTimed (writeWord v fun d w => { d with word := w })
    let i ← wordIndex f name
    return .assignTimed (writeWord v fun d w => { d with args := d.args.set i.val w i.isLt })
  | .ret .. | .branch .. | .guardEq .. => .error "expected an element operation"
  | .commit .. => .error "commit must follow a two-input cursor loop"
  | .ifLength .. => .error "a length branch requires a batch over a separate input"
  | .emit .. => .error "emit requires a function with a read-only array input"
  | .tryCall .. | .call .. | .forward .. => .error "cannot reborrow an array while an element is live"
  | .partition .. => .error "cannot search while an array element is live"
  | .atIndex .. => .error "cannot check an index while an array element is live"
  | .bounded .. | .ascend .. | .descend .. | .prefixes ..
  | .indexed .. | .each .. | .drain .. => .error "nested array loops are not allowed"
  | .reserve _ | .push .. =>
    .error "cannot reserve or push while borrowing an array element"

private def compileBody (f : ArrayFn) (item : String) (r : Bool) :=
  let rules : BlockRules _ (Body f.params.length r) r :=
    ⟨loopWord f item, Body.exit, Body.branch, itemStep f item r⟩
  rules.compile (.ok .finish)

private def forwardCall (fs : Table) (f : ArrayFn) (r : Bool) (name array : String)
    (args : List Expr) : Except String (Routine f.params.length r) := do
  checkArray f array
  let g ← fs.target name f.source
  let input ← prepareCall f g.decl args
  if same : g.decl.returnsWord = r then
    let callee : Routine g.decl.params.length r := same ▸ g.impl
    return callee.forwardFrame input fs.dispatch
  if r then throw s!"'{name}' does not return a word"
  throw s!"'{name}' returns a word, bind it with 'into' or use 'return call'"

/-- A prefix or final pass borrows exactly the live array. No local
    references escape into a helper or persist across calls. -/
private def fixedHelper (fs : Table) (name : String) (r : Bool) : Except String (Tail 0 false r) := do
  let fn ← fs.target name
  if arity : fn.decl.params.length = 0 then
    if same : fn.decl.returnsWord = r then
      let .fixed body := fn.impl
        | throw s!"'{name}' must preserve length and cannot reserve"
      return arity ▸ same ▸ body
    if r then throw s!"'{name}' does not return a word"
    throw s!"'{name}' must return no word"
  throw s!"'{name}' cannot require word arguments here"

abbrev EditContinuation (k : Nat) (r : Bool) :=
  (slot : Bool) → Except String (Tail k slot r)

mutual

/-- Keep one shared continuation per possible spare-slot state. A branch
    inherits its entry permission. A push consumes it along that path only.
    A return skips the continuation, including its fallthrough obligation. -/
def compileBlockTail (rule : LoopRule) (fs : Table) (f : ArrayFn) (room r : Bool)
    (ending : EditContinuation f.params.length r) :
    List ArrayStmt → Except String (Tail f.params.length room r)
  | [] => ending room
  | stmt :: rest => compileStatement rule fs f room r rest.isEmpty
      (fun slot => compileBlockTail rule fs f slot r ending rest) stmt
termination_by structural stmts => stmts

def compileStatement (rule : LoopRule) (fs : Table) (f : ArrayFn) (room r last : Bool)
    (next : EditContinuation f.params.length r) :
    ArrayStmt → Except String (Tail f.params.length room r)
  | .branch test yes no => do
    checkReachable yes no last
    let test ← compileCondition (param f) test
    let spent := next false
    let spare := if room then next true
                 else .error "cannot acquire a reserved slot in an edit block"
    let join : (slot : Bool) → Except String (Tail f.params.length slot r)
      | false => spent
      | true => spare
    return .branch test (← compileBlockTail rule fs f room r join yes)
      (← compileBlockTail rule fs f room r join no)
  | .ret v => do
    unless last do throw "return must end its block"
    return .exit (← compileExit (param f) r v)
  | .guardEq word value result => do
    let index ← wordIndex f word
    let value ← wordLiteral value
    let ret ← compileExit (param f) r result
    return .guardEq index value ret (← next room)
  | .prefixes cursor array body name => do
    checkArray f array
    let edit ← compileIndexed f cursor 1 (by decide) body
    let callee ← fixedHelper fs name false
    return .prefixes edit callee fs.dispatch (← next room)
  | .bounded limit body => do
    let scan ← compileRepeat fs f limit body
    return .bounded scan (← next room)
  | .ascend cursor array body => do
    checkArray f array
    let walk ← compileWalk .up f cursor body
    return .ascend walk (← next room)
  | .descend cursor array body => do
    checkArray f array
    let walk ← compileWalk .down f cursor body
    return .descend walk (← next room)
  | .atIndex cursor array offset hit miss => do
    let guard ← compileGuard fs f cursor offset hit miss array
    return .bounded guard (← next room)
  | .indexed cursor array d body => do
    checkArray f array
    if pos : 0 < d then
      let block ← compileIndexed f cursor d pos body
      return .indexed block pos (← next room)
    else throw "index loop divisor must be positive"
  | .partition item array test dest => do
    checkArray f array
    checkBinder f "search item" item
    let index ← wordIndex f dest
    let predicate ← formula (loopWord f item) test
    return .partition index predicate.read predicate.cost (← next room)
  | .each item array body reverse limit => do
    checkArray f array
    checkBinder f "loop item" item
    let body ← compileBody f item r body
    let tail ← next room
    match limit with
    | none => return .each (rule.apply body) tail reverse
    | some arg => return .limited body tail reverse (← Linear.Operand.compile f.params arg)
  | .set name expr => do
    let i ← wordIndex f name
    let v ← timedFormula (param f) expr
    return .assignTimed (writeWord v fun vars w => vars.set i.val w i.isLt) (← next room)
  | .call name array args dest => do
    let call ← compileFixedCall fs f name array args dest
    return call.before (← next room)
  | .forward name array args => do
    unless last do throw "return call must end its block"
    unless r do throw "'return call' requires a word result"
    let .fixed p ← forwardCall fs f r name array args
      | throw s!"'{name}' may grow or fail, delegate before any edits"
    return .allowSpare p
  | .push array word => do
    checkArray f array
    let value ← timedFormula (param f) word
    if reserved : room = true then
      let tail ← next false
      return reserved.symm ▸ Tail.push value tail
    else
      throw "push requires a successful reserve"
  | .tryCall .. => .error "try call must precede any edits or reservation"
  | .drain .. => .error "a cursor loop requires two read-only array inputs"
  | .commit .. => .error "commit must follow a two-input cursor loop"
  | .ifLength .. => .error "a length branch requires a batch over a separate input"
  | .emit .. => .error "emit requires a function with a read-only array input"
  | .reserve _ => .error "reserve must precede the function tail and may occur only once"
  | .mac .. => .error "mac requires a current loop item"
termination_by structural stmt => stmt

end

def compileTail (rule : LoopRule) (fs : Table) (f : ArrayFn) (room r : Bool) :=
  compileBlockTail rule fs f room r (fun _ => fallthrough r)

/-- Decompose the production tail compiler at a counted scan. The
    continuation keeps its slot permission and its full register frame. -/
theorem compileTail_indexed (rule : LoopRule) (fs : Table) (f : ArrayFn) (room r : Bool)
    (cursor array : String) {d : Nat} (pos : 0 < d) (ops : List IndexStmt) (rest : List ArrayStmt)
    {b : Indexed.Block f.params.length d} {t : Tail f.params.length room r}
    (arrayOK : checkArray f array = .ok ()) (body : compileIndexed f cursor d pos ops = .ok b)
    (tail : compileTail rule fs f room r rest = .ok t) :
    compileTail rule fs f room r (.indexed cursor array d ops :: rest) =
      .ok (.indexed b pos t) := by
  unfold compileTail at *
  rw [compileBlockTail, compileStatement]
  simp only [arrayOK, bind, Except.bind, dite_eq_left pos, body, tail]
  rfl

/-- Only a read-only guard chain may precede a fallible operation.
    Once a reservation succeeds the tail has a proof of a spare slot. -/
def compileProgram (rule : LoopRule) (fs : Table) (f : ArrayFn) (r : Bool) :
    List ArrayStmt → Except String (Routine f.params.length r)
  | .guardEq word value result :: rest => do
    let index ← wordIndex f word
    let value ← wordLiteral value
    let ret ← compileExit (param f) r result
    match ← compileProgram rule fs f r rest with
    | .fixed tail => return .fixed (.guardEq index value ret tail)
    | .growing prog => return .growing (.guardEq index value ret prog)
  | .branch test [.ret result] [] :: rest => do
    let test ← compileCondition (param f) test
    let ret ← compileExit (param f) r result
    match ← compileProgram rule fs f r rest with
    | .fixed tail => return .fixed (.guardReturn test ret tail)
    | .growing prog => return .growing (.guardReturn test ret prog)
  | .tryCall name array args dest :: rest => do
    checkArray f array
    let g ← fs.target name f.source
    let input ← prepareCall f g.decl args
    let bind ← callDestination f name g.decl.returnsWord dest
    let tail ← compileTail rule fs f false r rest
    match g.impl with
    | .fixed callee => return .fixed (.call callee bind input.cost input.timed tail fs.dispatch)
    | .growing callee => return .growing (.bind callee bind input.cost input.timed tail fs.dispatch)
  | .reserve array :: rest => do
    checkArray f array
    return .growing (.reserve (← compileTail rule fs f true r rest))
  | [.call name array args none] => do
    if r then throw "word function requires an explicit result"
    forwardCall fs f r name array args
  | [.forward name array args] => do
    unless r do throw "'return call' requires a word result"
    forwardCall fs f r name array args
  | stmts => return .fixed (← compileTail rule fs f false r stmts)

/-- A library can declare its own visit by branching on destination length.
    The call in the full arm must preserve length and cannot refuse. -/
private def visitArm (fs : Table) (f : ArrayFn) (body : List ArrayStmt) :
    Except String (Routine f.params.length false) := do
  let [.call name array args none] := body
    | throw "each length branch must contain one void helper call"
  forwardCall fs f false name array args

private def compileRoutine (fs : Table) (f : ArrayFn) (rule : Option LoopRule := none) :
    Except String (Routine f.params.length f.returnsWord × Option (Visit f.params.length)) := do
  unless f.inputs.isEmpty do throw "expected an ordinary array function"
  let init ← prepareLocals f
  if let [.ifLength array limit left right] := f.body then
    checkArray f array
    unless f.locals.isEmpty do throw "a named visit takes its state as parameters"
    let index ← wordIndex f limit
    let .growing below ← visitArm fs f left
      | throw "the below-limit branch of a named visit must call a growing helper"
    let .fixed full ← visitArm fs f right
      | throw "the full branch must preserve length and cannot reserve"
    if void : f.returnsWord = false then
      let v : Visit f.params.length := ⟨index, below, full⟩
      let impl ← Routine.choose (fun _ => pure (.growing v.program)) f.budget
      return (void.symm ▸ impl, some v)
    else throw "a named visit cannot return a word"
  let scope := { f with params := init.names }
  let build := fun rule => do
    let core ← compileProgram rule fs scope f.returnsWord f.body
    return core.init init.frame
  let impl ← match f.budget, rule with
    | none, some rule => do pure (← build rule).normalize
    | _, _ => Routine.choose build f.budget
  return (impl, none)

/-- Verify a declaration against earlier array functions. -/
def compile (f : ArrayFn) (fs : Table := {}) : Except String (Program f.params.length f.returnsWord) :=
  (compileRoutine fs f).map (·.1.code)

private def compileStep (f : ArrayFn) (item : String) (stmt : ArrayStmt) :
    Except String (Stream.Block f.params.length) := do
  let resolve := loopWord f item
  match stmt with
  | .set name value =>
    if name == item then throw s!"cannot write read-only element '{item}'"
    let i ← wordIndex f name
    return .assign i (← timedFormula resolve value)
  | .emit array value guard =>
    checkArray f array
    let emit := Stream.Block.emit (← timedFormula resolve value)
    if let some (name, lit) := guard then
      return .branch (.eqLit (← resolve name) (← wordLiteral lit)) emit .skip
    return emit
  | .branch test yes no =>
    let cond ← compileCondition resolve test
    let left ← yes.mapM (compileStep f item)
    let right ← no.mapM (compileStep f item)
    return .branch cond (left.foldl .seq .skip) (right.foldl .seq .skip)
  | _ => throw "a read-only input loop accepts set, emit and if, or a single helper call as the whole batch"

private def checkScan (f : ArrayFn) (item array : String) : Except String Unit := do
  unless f.inputs.contains array do throw s!"expected a read-only input, found '{array}'"
  checkBinder f "loop item" item

private def compileSteps (f : ArrayFn) (item : String) (body : List ArrayStmt) :
    Except String (Stream.Step f.params.length) := do
  let steps ← body.mapM (compileStep f item)
  return (steps.foldl Stream.Block.seq Stream.Block.skip).lower

private def headWord (f : ArrayFn) (x y name : String) :
    Except String (Cursor.Heads f.params.length → Word) := do
  if name == x then return (·.left)
  if name == y then return (·.right)
  let i ← wordIndex f name
  return fun heads => heads.vars[i]

private def compileScans (f : ArrayFn) :
    List ArrayStmt → Except String (Stream.Script f.params.length ×
      Exit (Vector Word f.params.length) f.returnsWord)
  | [] => do return (.empty, ← implicitExit f.returnsWord)
  | [.ret value] => do return (.empty, ← compileExit (param f) f.returnsWord value)
  | .emit array value none :: rest => do
    checkArray f array
    let expr ← timedFormula (param f) value
    let (later, exit) ← compileScans f rest
    return (.emit expr later, exit)
  | .each _ _ _ _ (some _) :: _ => .error "limit requires a single mutable array"
  | .each _ _ _ true none :: _ => .error "reverse requires a single mutable array"
  | .each item array body false none :: rest => do
    checkScan f item array
    let step ← compileSteps f item body
    let (later, exit) ← compileScans f rest
    return (.each (f.inputs.idxOf array) step later, exit)
  | _ => .error "a stream accepts input loops and emits followed by an optional return"

/-- The batch reserves before any edits. A fixed call preserves the slot
    needed by its suffix. A growing call consumes that permission and its
    fixed suffix is priced at up to one extra element by `Program.bind`.
    Preparing the whole bind rules out refusal even after earlier edits. -/
private def batchArm (fs : Table) (scope : ArrayFn) (item : String) :
    List ArrayStmt → Except String ((room : Bool) × Tail (scope.params.length + 1) room false)
  | [] => return ⟨false, .finish⟩
  | .call name array args none :: rest => do
    checkArray scope array
    let g ← fs.target name scope.source
    let ⟨cost, pass⟩ ← arguments (loopWord scope item) g args
    -- The extra immutable slot carries this visit's input item.
    let read := fun vars : Vector Word (scope.params.length + 1) =>
      pass ⟨vars.back, vars.pop⟩
    if h : g.decl.returnsWord = false then
      let callee : Routine g.decl.params.length false := h ▸ g.impl
      match callee, ← batchArm fs scope item rest with
      | .fixed p, ⟨room, tail⟩ =>
        return ⟨room, .call p .discard cost read tail fs.dispatch⟩
      | .growing p, ⟨false, tail⟩ =>
        return ⟨true, (p.bind .discard cost read tail fs.dispatch).prepared⟩
      | .growing _, ⟨true, _⟩ =>
        throw "a length branch can call at most one growing helper"
    throw s!"length branch helper '{name}' must return no word"
  | _ => .error "a batch length branch accepts only void helper calls"

/-- Publish the budget once, after the entire successful path is known.
    The entry guards are compiled outside this combination. -/
private def withBatchFinish (fs : Table) (f : ArrayFn) (rest : List ArrayStmt)
    (build : Option Cost → Except String StreamFn) : Except String StreamFn := do
  let finish := fun name array => do
    checkArray f array
    let callee ← fixedHelper fs name f.returnsWord
    let core ← build none
    core.finishBatch callee fs.dispatch f.budget
  match f.returnsWord, rest with
  | false, [] => build f.budget
  | false, [.call name array [] none]
  | true, [.forward name array []] => finish name array
  | true, [] | true, [.call ..] => throw "word function requires an explicit result"
  | false, [.forward ..] => throw "'return call' requires a word result"
  | _, _ => throw "a batch can only be followed by a single fixed-length call on its destination"

/-- The public words can parameterize growth. Private slots, even when
    initialized ahead of a guard, are never public growth parameters. -/
private structure StreamEntry (n : Nat) where
  params : List String
  prepared : Nat
  -- Only a successful two-pass stream repeats the initialization
  -- already performed for a leading test of a private slot.
  replay : Vector Word n → Timed Unit prepared

/-- A loop consisting of one destination call can reserve all the space
    in advance. The argument expressions only read the frame and current item. -/
private def compileStreamCore (fs : Table) (f : ArrayFn) (entry : StreamEntry f.params.length) : Except String StreamFn := do
  let init ← prepareLocals f
  let scope := { f with params := init.names }
  match f.body with
  | .drain x left y right predicate item body :: rest =>
    checkScan scope x left
    checkScan scope y right
    checkScan scope item left
    unless [x,y,item].Nodup do throw "cursor bindings must be distinct"
    unless f.inputs == [left,right] do
      throw "cursor loop requires both inputs in declaration order"
    let pred ← timedFormula (headWord scope x y) predicate
    let step ← compileSteps scope item body
    let prefer := fun heads => (pred heads).map fun w => w.val != 0
    if let [.commit array fields] := rest then
      checkArray f array
      if void : f.returnsWord = false then
        return ← Cursor.commit f void init.frame.cost init.frame.timed prefer step
          (← fields.mapM (formula (param scope)))
      else throw "a committing cursor cannot return a word"
    let ret ← match rest with
      | [] => implicitExit f.returnsWord
      | [.ret value] => compileExit (param scope) f.returnsWord value
      | _ => throw "a cursor loop must end the stream or be followed by a return or commit"
    Cursor.make f init.frame.cost init.frame.timed prefer step ret
  | .each item src [.ifLength dst limit left right] false none :: rest =>
    checkScan scope item src
    checkArray f dst
    unless f.inputs == [src] do throw "a bounded batch requires a single read-only input"
    unless entry.params.contains limit do throw s!"expected a word parameter for the growth limit, found '{limit}'"
    let index ← wordIndex f limit
    let below ← batchArm fs scope item left
    let ⟨false, full⟩ ← batchArm fs scope item right
      | throw "the full branch must preserve length and cannot reserve"
    let prepare := fun (frame : Vector Word init.names.length) word => frame.push word
    withBatchFinish fs f rest fun budget =>
      match below with
      | ⟨true, p⟩ => Batch.makeCapped { f with budget }
          (.branches index p full prepare) init.frame.cost init.frame.timed
      | ⟨false, p⟩ =>
        Batch.make { f with budget } (Batch.chooseFixed p full) init.frame.cost init.frame.timed 0 0
          (fun args frame x => .full ((prepare frame x).push (args.get index)) 0)
  | .each item src [.call name dst args none] false none :: rest
  | .each item src [.tryCall name dst args none] false none :: rest =>
    checkScan scope item src
    checkArray f dst
    unless f.inputs == [src] do throw "a batch call requires a single read-only input"
    let g ← fs.target name f.source
    let ⟨cost, pass⟩ ← arguments (loopWord scope item) g args
    if child : g.decl.returnsWord = false then
      let callee : Routine g.decl.params.length false := child ▸ g.impl
      let prepare := fun frame x => pass ⟨x, frame⟩
      -- An input item, local or computed limit may vary between visits.
      -- Only a bare incoming word names a stable public growth limit.
      if let some v := g.visit then
        if let some (.var limit) := args[v.index.val]? then
          if entry.params.contains limit then
            let i ← wordIndex f limit
            let policy ← v.policy i fs.dispatch cost prepare g.decl.budget
            return ← withBatchFinish fs f rest fun budget =>
              Batch.makeCapped { f with budget } policy init.frame.cost init.frame.timed
      withBatchFinish fs f rest fun budget =>
        match callee with
        | .fixed p => Batch.make { f with budget } p init.frame.cost init.frame.timed fs.dispatch cost (fun _ => prepare)
        | .growing p => Batch.make { f with budget } p.prepared init.frame.cost init.frame.timed fs.dispatch cost (fun _ => prepare)
    else throw "a batch call requires a void helper"
  | _ =>
    let (body, ret) ← compileScans scope f.body
    StreamFn.make f init.frame.cost entry.prepared init.frame.timed entry.replay body ret

/-- A parameter guard can be priced before borrowing any elements. The
    selected path pays for local initialization exactly once. -/
private def compileStreamGuards (fs : Table) (f : ArrayFn) (entry : StreamEntry f.params.length) : Except String StreamFn := do
  match _h : f.body with
  | (stmt@(.guardEq name literal result)) :: rest =>
    let tail ← compileStreamGuards fs { f with budget := none, body := rest } entry
    let index ← wordIndex tail.decl name
    let init ← prepareLocals tail.decl
    let scope := { tail.decl with params := init.names }
    let ret ← compileExit (param scope) tail.decl.returnsWord result
    tail.guard stmt f.budget index (← wordLiteral literal)
      ⟨init.frame.cost + ret.cost, fun args =>
        (init.frame.timed args).bind ret.run⟩
  | _ => compileStreamCore fs f entry
termination_by f.body.length
decreasing_by simp [_h]

/-- Parameter tests can run directly at entry. If a test reads a local,
    the entire guard chain runs inside the initialized frame. Keep the
    public parameter list separate for checking growth contracts. -/
private def compileStream (fs : Table) (f : ArrayFn) : Except String StreamFn := do
  -- A fixed edit makes no planning pass. All its conditions, even a
  -- leading literal guard, run on the same initialized frame.
  if f.body.all (fun
      | .atIndex .. | .indexed .. | .bounded .. | .branch .. | .set .. | .guardEq .. | .ret .. | .call .. => true
      | _ => false) then
    return ← Indexed.Edit.compile fs f
  let rec needsFrame : List ArrayStmt → Bool
    | .guardEq name _ _ :: rest => !f.params.contains name || needsFrame rest
    | _ => false
  if !needsFrame f.body then return ← compileStreamGuards fs f ⟨f.params, 0, fun _ => .full () 0⟩
  let init ← prepareLocals f
  -- The extended frame starts with the original arguments. The dry
  -- pass may change locals, so replay from that original prefix.
  if size : f.params.length ≤ init.names.length then
    let replay := fun vars : Vector Word init.names.length =>
      let args := (vars.take f.params.length).cast (Nat.min_eq_left size)
      (init.frame.timed args).map fun _ => ()
    let inner ← compileStreamGuards fs { f with params := init.names, locals := [], budget := none }
      ⟨f.params, init.frame.cost, replay⟩
    if h : init.names.length = inner.decl.params.length then
      inner.withFrame f init.frame.cost (fun args => (init.frame.timed args).map (·.cast h))
    else throw "stream frame changed arity"
  else throw "stream frame lost a parameter"

def wordArgs (f : ArrayFn) (args : List Nat) :
    Except String (Vector Word f.params.length) := do
  let words ← args.mapM wordLiteral
  if h : words.toArray.size = f.params.length then
    return ⟨words.toArray, h⟩
  else throw s!"'{f.name}' expects {f.params.length} word arguments, got {args.length}"

def resolveStream (table : Table) (name array : String) (inputs : List String) (args : List Nat) :
    Except String ((f : StreamFn) × Vector Word f.decl.params.length) := do
  let some f := table.streams.find? (·.decl.name == name)
    | throw s!"unknown stream function '{name}'"
  if f.decl.inputs.length != inputs.length then
    throw s!"'{name}' expects {f.decl.inputs.length} read-only arrays, got {inputs.length}"
  if inputs.contains array then throw s!"'{array}' cannot be borrowed as both output and input"
  return ⟨f, ← wordArgs f.decl args⟩

def resolve (table : Table) (name : String) (args : List Nat) :
    Except String ((f : Function) × Vector Word f.decl.params.length) := do
  let some f := table.functions.find? (·.decl.name == name)
    | do
      if let some reader := table.streams.find? (·.decl.name == name) then
        throw s!"'{name}' expects {reader.decl.inputs.length} read-only arrays, got 0"
      throw s!"unknown array function '{name}'"
  return ⟨f, ← wordArgs f.decl args⟩

/-- Argument values from the live store are irrelevant to name resolution.
    Resolve literal ranges, arity, aliasing and result delivery on both paths. -/
private def validateCall (fs : Table) (fn array : String) (inputs : List String)
    (args : List Nat) (deliver : Bool) : Except String Unit := do
  let returnsWord ← if inputs.isEmpty then do
    let ⟨f, _⟩ ← resolve fs fn args
    pure f.decl.returnsWord
  else do
    let ⟨f, _⟩ ← resolveStream fs fn array inputs args
    pure f.decl.returnsWord
  if deliver && !returnsWord then throw s!"'{fn}' does not return a word"

private def validateOp (fs : Table) (op : Op) : Except String Unit := do
  match op with
  | .bindOwner dest fn source args =>
    let ⟨f, _⟩ ← Linear.resolve fs.owners fn (args.map Expr.literalOrZero)
    Linear.Pattern.checkCall f.input f.output source dest
  | .apply fn array inputs args delivery _ _ =>
    let literals := args.map Expr.literalOrZero
    validateCall fs fn array inputs literals (match delivery with | .discard => false | _ => true)
  | _ => pure ()

private def validate (fs : Table) (op : Op) : Except (OpSite → String) Unit := do
  (validateOp fs op).mapError fun msg site => site.addContext op msg
  for (child, i) in op.children.attach.zipIdx do
    (validate fs child.val).mapError fun render site => render (site.children[i]?.getD default)
termination_by sizeOf op
decreasing_by exact Op.child_smaller child.property

/-- During diagnostic recovery only, omit all clients of an unavailable
    array or owner. Names always refer to earlier declarations. -/
def independentOwners (owners : List OwnFn) (available : String → Bool) : List OwnFn := Id.run do
  let mut known : Std.HashSet String := {}
  let mut found := []
  for f in owners do
    if (f.body.flatMap OwnStmt.references).all (fun
        | .owner _ n => known.contains n
        | .array n => available n
        | .typeName _ => true) then
      known := known.insert f.name
      found := f :: found
  return found.reverse

private def ownerErrors (p : Pool) (arrays : Table) (_ : List String) : List String :=
  let available := fun n => arrays.functions.any (·.decl.name == n) || arrays.streams.any (·.decl.name == n)
  match Linear.compile p.types (independentOwners p.owners available) arrays with
  | .ok _ => []
  | .error msg => [msg]

private def linkUsing (inlineCalls : Bool) (p : Pool) (rule : Option LoopRule)
    (source : Table) : Except String Table := do
  unless (p.functions.map ArrayFn.name).Nodup do throw "duplicate array function"
  unless p.imports.isEmpty do throw "unresolved library imports, load the source file first"
  for f in p.owners do
    if p.functions.any (·.name == f.name) then
      throw (f.source.addContext s!"duplicate function '{f.name}'")
  unless p.words.isEmpty do throw "unresolved word functions, load the source file first"
  for (name, _) in p.wordPrices do
    if p.functions.any (·.name == name) || p.owners.any (·.name == name) then
      throw s!"duplicate function '{name}'"
  let initial : Table := { types := p.types, words := p.wordPrices, dispatch := if inlineCalls then 0 else 1 }
  let blocked := fun (f : ArrayFn) (bad : List String) => f.calls.any bad.contains
  let previous ← checkDeclarations initial p.functions ArrayFn.name blocked (onFailure := ownerErrors p) fun previous f => do
    let body := if inlineCalls then { f with budget := none } else f
    let context := fun (msg : String) => f.source.addContext s!"in {f.name}: {msg}"
    if body.inputs.isEmpty && f.contract.isNone then
      let checked := if body.budget.isSome then
        source.functions.find? (·.decl.name == body.name) else none
      let fn ← match checked with
        | some fn => pure fn
        | none => do
          let (impl, visit) ← (compileRoutine previous body rule).mapError context
          pure ⟨body, impl, visit⟩
      return { previous with functions := fn :: previous.functions }
    else
      -- A public alias keeps the source witness. An alternate estimate
      -- can be incomparable to it, even when the target does less work.
      let checked := if f.contract.isSome || body.budget.isSome then
        source.streams.find? (·.decl.name == body.name) else none
      let stream ← match checked, f.contract with
        | some stream, _ => pure stream
        | none, some spec => (compileContract previous f spec).mapError context
        | none, none => (compileStream previous body).mapError context
      return { previous with streams := stream :: previous.streams }
  let arrays := { previous with functions := previous.functions.reverse, streams := previous.streams.reverse }
  -- Alternative array prices do not silently reprice already checked ownership contracts.
  let owners ← Linear.compile p.types p.owners (if inlineCalls || rule.isSome then source else arrays)
  let table := { arrays with owners }
  for op in p.body, i in [:p.body.length] do
    (validate table op).mapError fun render => render (p.sites[i]?.getD default)
  return table

def link (p : Pool) : Except String Table :=
  linkUsing false p none {}

/-- Inline ordinary helpers. Keep every public alias at its sealed implementation. -/
def linkInline (p : Pool) (source : Table) : Except String Table :=
  linkUsing true p none source

def linkWith (inlineCalls : Bool) (p : Pool) : Except String Table := do
  if !inlineCalls then return ← link p
  let source ← if !p.owners.isEmpty || p.functions.any (·.contract.isSome) then link p else pure {}
  linkInline p source

/-- Link the all-visits derivation after validating the source. Direct
    calls through explicit contracts keep the checked implementations. -/
def linkAllVisits (inlineCalls : Bool) (p : Pool) (source : Table) : Except String Table :=
  linkUsing inlineCalls p (some .allVisits) source

end V.Borrow
