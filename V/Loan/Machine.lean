import V.Buffer
import V.Loan.Range
import V.Scalar

/-!
# Fixed-length register machine

The target has type `Vector Word len` throughout. A call temporarily narrows
its visible prefix and supplies fresh locals and immutable reader bindings.
No operation can allocate, change a reader, or grow the target. A condition
splits the current state into disjoint core exits.
-/

namespace V.Loan
open Scalar

inductive Input where
  | target
  | reader (slot : Nat)
  deriving Repr, DecidableEq

inductive Index where
  | zero
  | checked (name : String)
  | derived (src : Input) (name : String) (position : Affine)
  deriving Repr

def Index.cost : Index → Nat
  | .derived _ _ a =>
    (if a.stride == 1 then 0 else 1) + (if a.offset == 0 then 0 else 1) +
      (if a.reverse then 2 else 0)
  | _ => 0

structure Query where
  src : Input
  item : String
  accept : Expr
  result : String
  deriving Repr

def Query.cost (q : Query) := q.accept.cost + 1

inductive Direction where
  | up | down
  deriving Repr, DecidableEq

/-- Test heap edges over naturals to reject wrapped word arithmetic. -/
def Direction.edge (d : Direction) (i j : Nat) : Bool :=
  match d with
  | .up => i != 0 && j == (i - 1) / 2
  | .down => j == 2*i + 1 || j == 2*i + 2

inductive Test where
  | word (e : Expr)
  | index (name : String) (e : Expr) (src : Input) (edge : Option Direction)
  deriving Repr

def Test.cost : Test → Nat
  | .word e => WordCode.guardCost e e.cost
  | .index _ e _ _ => e.cost + 1

inductive Action where
  | assign (name : String) (e : Expr)
  | load (name : String) (src : Input) (i : Index)
  | store (i : Index) (e : Expr)
  | swap (i j : Index)
  | stop
  | next
  | move (i : Index)
  | ret (e : Option Expr)
  deriving Repr

def Action.cost : Action → Nat
  | .assign _ e | .ret (some e) => e.cost + 1
  | .swap i j => 3 + i.cost + j.cost
  | .store i e => e.cost + 1 + i.cost
  | .load _ _ i | .move i => 1 + i.cost
  | .stop | .next | .ret none => 1

inductive Mode where
  | count
  | fixed (count : Nat)
  | bits
  | each (name : String) (backward : Bool) (cap : Option Expr)
  | forward (name : String) (width : Nat)
  | reverse (name : String)
  | walk (dir : Direction) (name : String)
  deriving Repr

structure Loop where
  src : Input
  mode : Mode
  deriving Repr

def Loop.limit (loop : Loop) : Bound :=
  match loop.mode with
  | .fixed k => .lit k
  | .bits | .walk .. => .depth
  | _ => .size

def Loop.setup (loop : Loop) : Nat :=
  match loop.mode with
  | .each _ _ (some cap) => 1 + cap.cost
  | _ => 1

structure Call where
  target : String
  readers : List (String × Nat)
  params : List String
  args : Args
  finish : Option Index
  result : Option String
  /-- The resolved callee's public price, including any nested calls. -/
  bill : Bound
  deriving Repr

inductive Flow where
  | active
  | next
  | move (i : Nat)
  | stop
  | done (x : Word)
  deriving DecidableEq

structure Cursor where
  pos : Nat := 0
  left : Nat := 0
  deriving Inhabited

structure Scope where
  span : Nat
  readers : List (Array Word)
  locals : Std.HashMap String Word
  flow : Flow := .active
  cursor : Cursor := {}

def Scope.start (target : String) (size : Nat) (readers : List (String × Array Word))
    (params : List String) (args : List Word) : Scope :=
  let vars : Std.HashMap String Word := {}
  let vars := (params.zip args).foldl (fun vs p => vs.insert p.1 p.2) vars
  let vars := vars.insert ("len(" ++ target ++ ")") (.ofNat 32 size)
  let vars := readers.foldl (fun vs p =>
    vs.insert ("len(" ++ p.1 ++ ")") (.ofNat 32 p.2.size)) vars
  ⟨size, readers.map Prod.snd, vars, .active, {}⟩

structure State (len : Nat) extends Scope where
  data : Vector Word len

variable {len : Nat}

namespace State

def env (s : State len) : Env := fun name => s.locals.getD name 0

def put (s : State len) (name : String) (x : Word) : State len :=
  { s with locals := s.locals.insert name x }

def size (s : State len) : Input → Nat
  | .target => s.span
  | .reader slot => (s.readers.getD slot #[]).size

def read (s : State len) (src : Input) (i : Nat) : Word :=
  match src with
  | .target => if i < s.span then s.data.getD i 0 else 0
  | .reader slot => (s.readers.getD slot #[])[i]?.getD 0

def write (s : State len) (i : Nat) (x : Word) : State len :=
  if i < s.span then {s with data := s.data.setIfInBounds i x} else s

def idx (s : State len) : Index → Nat
  | .zero => 0
  | .checked name => (s.env name).toNat
  | .derived src name a => a.atIndex (s.size src) (s.env name).toNat

theorem derived_lt (s : State len) (src : Input) (name : String) (a : Affine)
    (valid : (s.env name).toNat < s.size src / a.width) :
    s.idx (.derived src name a) < s.size src := a.in_bounds valid

def accepts (s : State len) (q : Query) (i : Nat) : Bool :=
  q.accept.eval (Scalar.put s.env q.item (s.read q.src i)) != 0

def report (s : State len) (q : Query) (pos : Nat) : State len :=
  s.put q.result (BitVec.ofNat 32 (min pos (2^32 - 1)))

def test (s : State len) : Test → Sum (State len) (State len)
  | .word e => if e.eval s.env != 0 then .inl s else .inr s
  | .index name e src edge =>
    let x := e.eval s.env
    if x.toNat < s.size src && edge.all (·.edge s.cursor.pos x.toNat) then
      .inl (s.put name x)
    else .inr s

def act (s : State len) : Action → State len
  | .assign name e => s.put name (e.eval s.env)
  | .load name src i => s.put name (s.read src (s.idx i))
  | .store i e => s.write (s.idx i) (e.eval s.env)
  | .swap i j =>
    let x := s.idx i
    let y := s.idx j
    (s.write x (s.read .target y)).write y (s.read .target x)
  | .stop => {s with flow := .stop}
  | .next => {s with flow := .next}
  | .move i => {s with flow := .move (s.idx i)}
  | .ret e => {s with flow := .done ((e.map (·.eval s.env)).getD 0)}

def result (s : State len) : Word :=
  match s.flow with
  | .done x => x
  | _ => 0

def enter (s : State len) (call : Call) : State len × Scope :=
  let last := (call.finish.map s.idx).getD s.span
  let refs := call.readers.map fun (name, i) => (name, s.readers.getD i #[])
  let scope := Scope.start call.target (min last s.span) refs call.params (call.args.run s.env).1
  (⟨scope, s.data⟩, s.toScope)

def leave (s : State len) (outer : Scope) (result : Option String) : State len :=
  let restored : State len := ⟨outer, s.data⟩
  match result with
  | some name => restored.put name s.result
  | none => restored

def startLoop (s : State len) (loop : Loop) : State len × Cursor :=
  let n := s.size loop.src
  let cursor : Cursor := match loop.mode with
    | .count => ⟨0, n⟩
    | .forward _ width => ⟨0, n / width⟩
    | .fixed k => ⟨0, k⟩
    | .each _ backward cap =>
      let count := min n ((cap.map fun e => (e.eval s.env).toNat).getD n)
      ⟨if backward then n-1 else 0, count⟩
    | .reverse _ => ⟨n-1, n-1⟩
    | .bits | .walk .down _ => ⟨0, bits n⟩
    | .walk .up _ => ⟨n-1, bits n⟩
  ({ s with cursor }, s.cursor)

/-- The core loop supplies uniform fuel. A shorter reader, a break or a
return bypasses the body for the unused iterations. -/
def visit (s : State len) (loop : Loop) : Sum (State len) (State len) :=
  if s.cursor.left == 0 || s.flow != .active then .inr s
  else
    match loop.mode with
    | .count | .bits | .fixed _ => .inl s
    | .each x _ _ =>
      if s.cursor.pos < s.size loop.src then .inl (s.put x (s.read loop.src s.cursor.pos))
      else .inr s
    | .forward x width =>
      if s.cursor.pos < s.size loop.src / width ∧ s.cursor.pos < 2^32 then
        .inl (s.put x (.ofNat 32 s.cursor.pos))
      else .inr s
    | .reverse x | .walk _ x =>
      if s.cursor.pos < s.size loop.src ∧ s.cursor.pos < 2^32 then
        .inl (s.put x (.ofNat 32 s.cursor.pos))
      else .inr s

/-- Write back a focused word even when the body exits early. A heap walk
requires an explicit checked successor. Other loops advance by default. -/
def advance (s : State len) (loop : Loop) : State len :=
  let i := s.cursor.pos
  let s := match loop.src, loop.mode with
    | .target, .each name _ _ => s.write i (s.env name)
    | _, _ => s
  let next := match loop.mode with
    | .walk .. => match s.flow with
      | .move j => some j
      | _ => none
    | .reverse _ | .each _ true _ => some (i - 1)
    | _ => some (i + 1)
  match s.flow with
  | .done _ => s
  | .stop => {s with flow := .active, cursor := {}}
  | _ => {s with flow := .active,
                 cursor := ⟨next.getD 0, if next.isSome then s.cursor.left-1 else 0⟩}

end State

inductive Op (len : Nat) : Type → Type → Type where
  | act (a : Action) : Op len (State len) (State len)
  | active : Op len (State len) (Sum (State len) (State len))
  | test (t : Test) : Op len (State len) (Sum (State len) (State len))
  | startLoop (l : Loop) : Op len (State len) (State len × Cursor)
  | visit (l : Loop) : Op len (State len) (Sum (State len) (State len))
  | advance (l : Loop) : Op len (State len) (State len)
  | endLoop : Op len (State len × Cursor) (State len)
  | beginSearch (q : Query) : Op len (State len) (State len × Window)
  | probe (q : Query) : Op len (State len × Window) (State len × Window)
  | finishSearch (q : Query) : Op len (State len × Window) (State len)
  | enter (c : Call) : Op len (State len) (State len × Scope)
  | leave (name : Option String) : Op len (State len × Scope) (State len)

def price : Price (Op len)
  | _, _, .act a => .tick a.cost
  | _, _, .test t => .tick t.cost
  | _, _, .startLoop l => .tick l.setup
  | _, _, .visit _ => .tick 1
  | _, _, .beginSearch _ | _, _, .finishSearch _ => .tick 1
  | _, _, .probe q => .tick q.cost
  | _, _, .enter c => .tick (c.args.cost + 1)
  | _, _, _ => .tick 0

def sem : Sem (Op len)
  | _, _, .act a, s, _ => (s.act a, .tick a.cost)
  | _, _, .test t, s, _ => (s.test t, .tick t.cost)
  | _, _, .active, s, _ => (if s.flow == .active then .inl s else .inr s, .zero)
  | _, _, .startLoop l, s, _ => (s.startLoop l, .tick l.setup)
  | _, _, .visit l, s, _ => (s.visit l, .tick 1)
  | _, _, .advance l, s, _ => (s.advance l, .zero)
  | _, _, .endLoop, (s, c), _ => ({s with cursor := c}, .zero)
  | _, _, .beginSearch q, s, _ => ((s, ⟨0, s.size q.src⟩), .tick 1)
  | _, _, .probe q, (s, w), _ => ((s, w.step (s.accepts q)), .tick q.cost)
  | _, _, .finishSearch q, (s, w), _ => (s.report q w.lo, .tick 1)
  | _, _, .enter c, s, _ => (s.enter c, .tick (c.args.cost + 1))
  | _, _, .leave name, (s, outer), _ => (s.leave outer name, .zero)

theorem priced : Prog.Priced (sem (len := len)) price := by
  intro A B op a space
  cases op <;> exact .refl _

end V.Loan
