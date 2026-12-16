import V.Syntax
import V.WordTerm

namespace V

def atLine (line : Nat) (label msg : String) : String :=
  if line == 0 then msg else s!"{msg}\n  at line {line}: {label}"

/-- Declaration location. A zero line indicates that only the file may be known. -/
structure SourceLocation where
  line : Nat := 0
  path : String := ""
  calls : List (String × Nat) := []
  identifiers : List (String × Nat) := []
  deriving Repr, Inhabited

/-- A lookup failure applies to every use of this name. Report the first
    such call in source order and retain the declaration as context. -/
def SourceLocation.atCall (loc : SourceLocation) (name msg : String) : String :=
  match loc.calls.lookup name with
  | some line => atLine line s!"call {name}" msg
  | none => msg

/-- While lookup errors still carry text, narrow the location only when
    one quoted identifier has an unambiguous line. Keep existing call
    sites, explicit labels and declaration-level proof errors intact. -/
private def SourceLocation.errorLine (loc : SourceLocation) (msg : String) : Nat := Id.run do
  if msg.contains "\n" then return loc.line
  let [reason, name, _] := msg.splitOn "'" | return loc.line
  unless reason.contains "unknown " || reason.contains "cannot assign" do return loc.line
  let some line := loc.identifiers.lookup name | return loc.line
  if loc.identifiers.any (fun (n,l) => n == name && l != line) then return loc.line
  return line

def SourceLocation.addContext (loc : SourceLocation) (msg : String) : String :=
  if msg.contains "\n  at line " then
    if loc.path.isEmpty then msg else msg.replace "\n  at line " s!"\n  at {loc.path}:"
  else
    let line := loc.errorLine msg
    if line == 0 then
      if loc.path.isEmpty then msg else s!"{loc.path}: {msg}"
    else if loc.path.isEmpty then s!"{msg}\n  at line {line}"
    else s!"{msg}\n  at {loc.path}:{line}"

/-- An evaluated value and the work spent under a static allowance. -/
structure Timed (α : Type) (cost : Nat) where
  val : α
  spent : Nat
  paid : spent ≤ cost

def Timed.full (value : α) (cost : Nat) : Timed α cost :=
  ⟨value, cost, Nat.le_refl _⟩

def Timed.map (f : α → β) (x : Timed α n) : Timed β n :=
  ⟨f x.val, x.spent, x.paid⟩

def Timed.bind (x : Timed α m) (f : α → Timed β n) : Timed β (m + n) :=
  let y := f x.val
  ⟨y.val, x.spent + y.spent, Nat.add_le_add x.paid y.paid⟩

/-- A caller evaluates arguments once before entering the closed word body. -/
structure WordCode where
  params : List String
  cost : Nat
  run : Vector Word params.length → Timed Word cost
  variableCost : Bool := false
  resultCap : Option Nat := none
  resultEq : Option (WordTerm params.length) := none
  correct : ∀ t, resultEq = some t → ∀ xs, (run xs).val = t.eval xs
  within : ∀ xs, (run xs).val.val ≤ resultCap.getD (radix - 1)
  interpret : Vector Word params.length → Word × Nat
  adequate : ∀ xs, ((run xs).val, (run xs).spent) = interpret xs

def WordCode.read (code : WordCode) (args : Vector Word code.params.length) : Word :=
  (code.run args).val

instance : Repr WordCode where
  reprPrec c _ := s!"word function ({c.params.length} arguments, {c.cost} steps)"

inductive Expr where
  | lit (k : Nat)
  | var (name : String)
  | bin (op : Bin) (a b : Expr)
  | compare (op : Cmp) (a b : Expr)
  | select (condition yes no : Expr)
  | length (path : String)
  | min (left right : Expr)
  | invoke (name : String) (args : List Expr) (code : Option WordCode)
  deriving Repr, Inhabited

mutual
/-- A word operation costs one tick in addition to its operands.
    Selection evaluates and charges both alternatives. -/
def Expr.cost : Expr → Nat
  | .lit _ | .var _ | .length _ => 1
  | .bin _ l r | .compare _ l r | .min l r => l.cost + r.cost + 1
  | .select c y n => c.cost + y.cost + n.cost + 1
  | .invoke _ args code => Expr.argsCost args + (code.map WordCode.cost).getD 0

def Expr.argsCost : List Expr → Nat
  | [] => 0
  | arg :: args => arg.cost + Expr.argsCost args
end

inductive IndexExpr where
  | lit (n : Nat)
  | var (name : String)
  | length (array : String)
  | add (a b : IndexExpr)
  | sub (a b : IndexExpr)
  | mul (a b : IndexExpr)
  | div (a : IndexExpr) (d : Nat)
  deriving Repr, Inhabited

inductive IndexStmt where
  | load (array : String) (index : IndexExpr) (dest : String)
  | store (array : String) (index : IndexExpr) (value : Expr)
  | swap (left : String) (i : IndexExpr) (right : String) (j : IndexExpr)
  | set (name : String) (value : Expr)
  | call (fn array : String) (args : List Expr) (dest : Option String)
  deriving Repr, Inhabited

inductive RepeatBound where
  | counted (cursor array : String) (divisor : Nat)
  | fixed (visits : Nat)
  | length (array : String)
  | bits (array : String)
  | amortized (limit : RepeatBound) (cursor : String) (stride : Nat)
  deriving Repr, Inhabited

/-- A block may fall through to its enclosing continuation. A probe
    introduces one address in the successful arm only. The driver supplies
    the probe syntax and the evidence required to resume a traversal. -/
inductive PathStmt (Probe Next : Type) where
  | done
  | step (op : IndexStmt) (rest : PathStmt Probe Next)
  | branch (test : Expr) (yes no rest : PathStmt Probe Next)
  | probe (name : String) (index : Probe) (yes no rest : PathStmt Probe Next)
  | nested (limit : RepeatBound) (body rest : PathStmt Probe Next)
  | next (value : Next)
  | stop
  deriving Repr, Inhabited

abbrev DescentStmt := PathStmt IndexExpr String
abbrev RepeatStmt := PathStmt (Expr × String) Unit

inductive OwnArg where
  | lit (n : Nat)
  | var (name : String)
  deriving Repr, Inhabited

inductive ArrayStmt where
  | commit (array : String) (fields : List Expr)
  | guardEq (word : String) (value : Nat) (result : Option Expr)
  | branch (test : Expr) (yes no : List ArrayStmt)
  | ifLength (array limit : String) (below full : List ArrayStmt)
  | reserve (array : String)
  | each (item array : String) (body : List ArrayStmt) (reverse : Bool) (limit : Option OwnArg)
  | drain (x left y right : String) (predicate : Expr) (item : String) (body : List ArrayStmt)
  | mac (item factor carry : String)
  | push (array : String) (value : Expr)
  | set (name : String) (value : Expr)
  | call (fn array : String) (args : List Expr) (dest : Option String)
  | tryCall (fn array : String) (args : List Expr) (dest : Option String)
  | emit (array : String) (value : Expr) (condition : Option (String × Nat))
  | forward (fn array : String) (args : List Expr)
  | ret (value : Option Expr)
  | partition (item array : String) (predicate : Expr) (dest : String)
  | indexed (cursor array : String) (divisor : Nat) (body : List IndexStmt)
  | bounded (limit : RepeatBound) (body : RepeatStmt)
  | descend (cursor array : String) (body : DescentStmt)
  | ascend (cursor array : String) (body : DescentStmt)
  | prefixes (cursor array : String) (body : List IndexStmt) (fn : String)
  | atIndex (cursor array : String) (offset : Expr) (hit miss : RepeatStmt)
  deriving Repr, Inhabited

structure WordFn where
  name : String
  params : List String
  budget : Option Nat
  resultCap : Option Nat := none
  resultEq : Option Expr := none
  body : List ArrayStmt
  locals : List (String × Expr) := []
  source : SourceLocation := {}
  deriving Repr, Inhabited

structure StreamContract where
  target : String
  frames : Nat
  limit : String
  refusal : Nat
  deriving Repr, Inhabited

structure ArrayFn where
  name : String
  array : String
  params : List String
  budget : Option Cost
  body : List ArrayStmt
  returnsWord : Bool := false
  inputs : List String := []
  locals : List (String × Expr) := []
  contract : Option StreamContract := none
  /-- Diagnostic flag set after loading, never by source syntax. -/
  traceIndex : Bool := false
  source : SourceLocation := {}
  deriving Repr, Inhabited

def IndexStmt.calls : IndexStmt → List String
  | .call fn .. => [fn]
  | .load .. | .store .. | .swap .. | .set .. => []

/-- A shared continuation appears once, after the two arms in source order. -/
def PathStmt.calls : PathStmt P N → List String
  | .step stmt rest => stmt.calls ++ rest.calls
  | .branch _ yes no rest | .probe _ _ yes no rest => yes.calls ++ no.calls ++ rest.calls
  | .nested _ body rest => body.calls ++ rest.calls
  | .done | .next .. | .stop => []

/-- All array functions referenced by a statement, in source order. -/
def ArrayStmt.calls : ArrayStmt → List String
  | .call fn .. | .tryCall fn .. | .forward fn .. => [fn]
  | .indexed _ _ _ body => body.flatMap IndexStmt.calls
  | .prefixes _ _ body fn => body.flatMap IndexStmt.calls ++ [fn]
  | .bounded _ body => body.calls
  | .descend _ _ body | .ascend _ _ body => body.calls
  | .atIndex _ _ _ hit miss => hit.calls ++ miss.calls
  | .branch _ below full | .ifLength _ _ below full => below.flatMap ArrayStmt.calls ++ full.flatMap ArrayStmt.calls
  | .each _ _ body _ _ | .drain _ _ _ _ _ _ body => body.flatMap ArrayStmt.calls
  | .guardEq .. | .reserve .. | .mac .. | .push .. | .set .. | .emit .. | .ret ..
  | .commit .. | .partition .. => []

def ArrayFn.calls (fn : ArrayFn) : List String :=
  fn.contract.toList.map (·.target) ++ fn.body.flatMap ArrayStmt.calls

/-- Product types and pool binding patterns share the same binary shape.
    In a type the leaves are nominal names, in a pattern they are handles. -/
inductive OwnShape where
  | name (value : String)
  | pair (left right : OwnShape)
  deriving Repr, Inhabited, BEq

instance : Coe String OwnShape := ⟨OwnShape.name⟩

def OwnShape.pretty : OwnShape → String
  | .name value => value
  | .pair left right => s!"({left.pretty}, {right.pretty})"

instance : ToString OwnShape := ⟨OwnShape.pretty⟩

def OwnShape.names : OwnShape → List String
  | .name value => [value]
  | .pair left right => left.names ++ right.names

inductive CallMode where
  | linked
  | contract
  deriving Repr, Inhabited, BEq

inductive TrimEnd where
  | front | back
  deriving Repr, Inhabited

inductive MeasureSource where
  | word (value : OwnArg)
  | input (path : List Bool) (name : String)
  deriving Repr, Inhabited

structure MeasureClaim where
  exitTag : Option String := none
  path : List Bool := []
  target : String
  source : MeasureSource
  deriving Repr, Inhabited

inductive OwnStmt where
  /-- Check the shape used for source projections before erasing the labels. -/
  | owners (line : Nat) (shape : OwnShape)
  | checkpoint (line : Nat) (goal : Option MeasureClaim)
  | save (value : OwnArg)
  | take (name : String)
  | word (name : String) (expr : Expr)
  | branch (test : Expr) (yes no : List OwnStmt)
  | commit (values : List OwnArg)
  | scratch (body refused : List OwnStmt)
  | start
  | advance (item : String) (edit : Expr)
  | focus (right : Bool) (body : List OwnStmt)
  | reserve (arg : OwnArg)
  | trim (arg : OwnArg) (side : TrimEnd)
  | fill (arg : OwnArg)
  | cancel
  | wrap (typeName tag : String)
  | cases (side : Option Bool) (arms : List (String × List OwnStmt))
  | call (mode : CallMode) (fn : String) (args : List OwnArg)
  | borrow (fn : String) (args : List OwnArg)
  | borrowInto (path : List Bool) (fn : String) (args : List OwnArg) (dest : String)
  | borrowThen (path : List Bool) (fn : String) (args : List OwnArg) (dest : String)
      (yes no : List OwnStmt)
  | reorder (source target : OwnShape)
  deriving Repr, Inhabited

/-- Keep the namespace until after import visibility has been checked.
    Whether a borrow names a contract becomes known after linking. -/
inductive OwnReference where
  | owner (mode : CallMode) (name : String)
  | array (name : String)
  | typeName (name : String)
  deriving BEq, Repr

/-- References in source order. Adding a statement requires deciding which
    declarations it can reach, including those nested under its branches. -/
def OwnStmt.references : OwnStmt → List OwnReference
  | .call mode name _ => [.owner mode name]
  | .borrow name _ | .borrowInto _ name _ _ => [.array name]
  | .borrowThen _ name _ _ yes no => .array name :: (yes.flatMap references ++ no.flatMap references)
  | .wrap name _ => [.typeName name]
  | .branch _ yes no | .scratch yes no => yes.flatMap references ++ no.flatMap references
  | .focus _ body => body.flatMap references
  | .cases _ arms => arms.flatMap fun arm => arm.2.flatMap references
  | .owners .. | .checkpoint .. | .save .. | .take .. | .word .. | .commit .. | .start | .advance ..
  | .reserve .. | .trim .. | .fill .. | .cancel | .reorder .. => []
decreasing_by
  all_goals decreasing_tactic
  have := List.sizeOf_lt_of_mem ‹arm ∈ arms›
  cases arm
  simp_all
  omega

/-- A summary only needs the function name and the proof boundary. -/
def OwnStmt.calls (aliases : Std.HashSet String) (stmt : OwnStmt) : List (CallMode × String) :=
  stmt.references.filterMap fun
    | .owner mode name => some (mode, name)
    | .array name => some (if aliases.contains name then .contract else .linked, name)
    | .typeName _ => none

structure MeasureDecl where
  name : String
  source : String
  path : List Bool := []
  deriving Repr, Inhabited

structure LinearType where
  name : String
  cases : List (String × OwnShape)
  publicCases : Bool := false
  origin : String := ""
  measures : List MeasureDecl := []
  deriving Repr, Inhabited

structure OwnHint where
  guard : Option (String × OwnArg) := none
  grant : Option Expr := none
  extra : Option Expr := none
  frames : Option Nat := none
  debit : Option Expr := none
  growth : Option Expr := none
  deriving Repr, Inhabited

structure ExitClaim where
  exitTag : String
  param : String
  positive : Bool
  deriving Repr, Inhabited

/-- Statement sites mirror each block after expression lowering.
    Children follow source order, including reversed match arms. -/
inductive OwnSite where
  | node (line : Nat) (blocks : List (List OwnSite))
  deriving Repr, Inhabited

def OwnSite.child (sites : List OwnSite) (i : Nat) : List OwnSite :=
  match sites with
  | .node _ blocks :: _ => blocks[i]?.getD []
  | [] => []

def OwnSite.locate (sites : List OwnSite) (msg : String) : String :=
  match sites with
  | .node line _ :: _ =>
    if line == 0 || msg.contains "\n  at " || msg.startsWith "line " then msg
    else s!"{msg}\n  at line {line}"
  | [] => msg

structure OwnFn where
  name : String
  input : OwnShape
  output : OwnShape
  params : List String
  body : List OwnStmt
  sites : List OwnSite := []
  origin : String := ""
  hints : List OwnHint := []
  measures : List MeasureClaim := []
  conditions : List ExitClaim := []
  exitBudgets : List (String × OwnHint) := []
  progress : Option Expr := none
  amortized : Option (Expr × Expr) := none
  /-- Diagnostic flag set after loading, never by source syntax. -/
  traceIndex : Bool := false
  source : SourceLocation := {}
  deriving Repr, Inhabited

inductive Delivery where
  | discard
  | push (dest : String)
  | bind (dest : String)
  deriving Repr, Inhabited

/-- Commands at the host boundary. A pool is a finite, closed ownership scope. -/
inductive Op where
  | word (name : String) (value : Expr)
  | assign (name : String) (value : Expr)
  | branch (test : Expr) (yes no : List Op)
  | apply (fn array : String) (inputs : List String) (args : List Expr)
      (delivery : Delivery) (success : List Op) (fallback : Option (List Op))
  | draw (amount : Nat)
  | release (amount : Nat)
  | burn (amount : Nat)
  | queue (name : String)
  | array (name : String)
  | push (name : String) (value : Expr)
  | pop (name : String)
  | read (name : String) (index : Nat)
  | write (name : String) (index value : Nat)
  | muladd (name : String) (factor addend : Nat)
  | move (name dest : String)
  | drop (name : String)
  | spawn (name fn : String) (n x : Nat)
  | spawnFrom (name fn : String) (n : Nat) (queue : String)
  | grant (name : String) (amount : Nat)
  | dispatch (name : String)
  | cancel (name : String)
  | bindOwner (dest : OwnShape) (fn : String) (source : OwnShape) (args : List Expr)
  deriving Repr, Inhabited

/-- A short source description, independent of the execution trace. -/
def Op.label : Op → String
  | .word name _ => s!"word {name}"
  | .assign name _ => s!"set {name}"
  | .branch .. => "if"
  | .apply fn .. | .bindOwner _ fn .. => s!"call {fn}"
  | .draw n => s!"draw {n}"
  | .release n => s!"release {n}"
  | .burn n => s!"burn {n}"
  | .queue name => s!"queue {name}"
  | .array name => s!"array {name}"
  | .push name (.lit n) => s!"push {name} {n}"
  | .push name _ => s!"push {name}"
  | .pop name => s!"pop {name}"
  | .read name i => s!"read {name} {i}"
  | .write name i n => s!"write {name} {i} {n}"
  | .muladd name a b => s!"muladd {name} {a} {b}"
  | .move name dest => s!"move {name} {dest}"
  | .drop name => s!"drop {name}"
  | .spawn name fn .. | .spawnFrom name fn .. => s!"spawn {name} {fn}"
  | .grant name n => s!"grant {name} {n}"
  | .dispatch name => s!"dispatch {name}"
  | .cancel name => s!"cancel {name}"

/-- Diagnostic metadata only. Children follow Op.children in source order. -/
inductive OpSite where
  | node (line : Nat) (children : List OpSite)
  deriving Repr, Inhabited

def OpSite.children : OpSite → List OpSite
  | .node _ children => children

def OpSite.addContext (site : OpSite) (op : Op) (msg : String) : String :=
  match site with
  | .node line _ => atLine line op.label msg

structure Pool where
  steps : Nat
  cells : Nat
  slots : Nat
  frames : Nat
  body : List Op
  functions : List ArrayFn := []
  imports : List String := []
  types : List LinearType := []
  owners : List OwnFn := []
  sites : List OpSite := []
  words : List WordFn := []
  wordPrices : List (String × WordCode) := []
  deriving Repr, Inhabited

end V
