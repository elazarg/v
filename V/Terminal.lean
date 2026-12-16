import V.Decimal
import V.Turn

namespace V.Terminal

private def arithmetic : Bin → Nat → Nat → Nat
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .mod => (· % ·)

private structure Value (k : Nat) where
  steps : Nat
  read : Nat → Vector Nat k → Nat

private def fieldIndex (names : List String) (name : String) : Except String (Fin names.length) :=
  let i := names.idxOf name
  if h : i < names.length then .ok ⟨i, h⟩ else .error s!"unknown state field '{name}'"

private def expression (names : List String) (param : Option String) :
    Expr → Except String (Value names.length)
  | .lit n => .ok ⟨1, fun _ _ => n⟩
  | .var name => do
    if param == some name then return ⟨1, fun a _ => a⟩
    let i ← fieldIndex names name
    return ⟨1, fun _ regs => regs[i]⟩
  | .bin op left right => do
    let l ← expression names param left
    let r ← expression names param right
    return ⟨l.steps + r.steps + 1, fun a regs => arithmetic op (l.read a regs) (r.read a regs)⟩
  | .invoke .. | .compare .. | .select .. | .length .. | .min .. =>
    .error "expected a terminal arithmetic expression"

private def sizeArg (names : List String) (param : Option String) :
    Count → Except String (SizeArg names.length)
  | .lit n => .ok ⟨n, 0, fun _ _ => n, fun _ _ => Nat.le_refl _⟩
  | .capped value limit => do
    let v ← expression names param value
    return ⟨limit, v.steps + 2, fun a regs => min (v.read a regs) limit,
      fun _ _ => Nat.min_le_right _ _⟩

private def lower (env : List Entry) (names : List String) (param : Option String) :
    Stmt → Except String (Block names.length)
  | .skip => .ok (.fixed 0 fun _ s => s)
  | .stop => .ok (.fixed 1 fun _ s => { s with stopped := true })
  | .say text => .ok (.fixed 1 fun _ s => { s with output := text :: s.output })
  | .showNum label value => do
    let v ← expression names param value
    return .fixed (v.steps + 1) fun a s =>
      { s with output := (label ++ toString (v.read a s.regs)) :: s.output }
  | .set name value => do
    let i ← fieldIndex names name
    let v ← expression names param value
    return .fixed (v.steps + 1) fun a s =>
      { s with regs := s.regs.set i.val (v.read a s.regs) i.isLt }
  | .seq x y => do
    return .seq (← lower env names param x) (← lower env names param y)
  | .branch op left right yes no => do
    let l ← expression names param left
    let r ← expression names param right
    return .branch (fun a regs => op.test (l.read a regs) (r.read a regs))
      (l.steps + r.steps + 1) (← lower env names param yes) (← lower env names param no)
  | .times n body => do
    return .times (← sizeArg names param n) (← lower env names param body)
  | .call fn n x dest => do
    let some entry := lookup env fn | throw s!"unknown function '{fn}'"
    let v ← expression names param x
    return .call entry (← sizeArg names param n) (1 + v.steps) v.read (← fieldIndex names dest)

private def namesOf (t : Terminal) := t.fields.map Prod.fst

structure Event (t : Terminal) where
  block : Block (namesOf t).length
  fits : block.steps ≤ t.steps ∧ block.frames ≤ t.frames

structure Ready (t : Terminal) where
  startup : Event t
  commands : List (String × Option String × Event t)

private def overLimit (label unit : String) (need limit : Nat) :=
  let suffix := if need == 1 then "" else "s"
  s!"{label} needs {need} {unit}{suffix}, limit {limit}"

private def admit (env : List Entry) (t : Terminal) (label : String) (param : Option String)
    (body : Stmt) : Except String (Event t) := do
  let block ← (lower env (namesOf t) param body).mapError (fun msg => s!"{label}: {msg}")
  if hs : block.steps ≤ t.steps then
    if hf : block.frames ≤ t.frames then return ⟨block, hs, hf⟩
    else throw (overLimit label "frame" block.frames t.frames)
  else throw (overLimit label "step" block.steps t.steps)

def compile (env : List Entry) (t : Terminal) : Except String (Ready t) := do
  unless (namesOf t).Nodup do throw "duplicate state field"
  unless (t.handlers.map Handler.name).Nodup do throw "duplicate command"
  if t.handlers.isEmpty then throw "terminal needs at least one command"
  let startup ← admit env t "start" none t.start
  let commands ← t.handlers.mapM fun h => do
    if h.name == "quit" then throw "'quit' is reserved for the terminal"
    if let some name := h.param then
      if (namesOf t).contains name then throw s!"on {h.name}: '{name}' shadows a state field"
    return (h.name, h.param, ← admit env t s!"on {h.name}" h.param h.body)
  return ⟨startup, commands⟩

variable {t : Terminal}

def describe (r : Ready t) : List String :=
  let summary (label : String) (e : Event t) :=
    s!"{label} steps at_most {e.block.steps} frames {e.block.frames}"
  s!"terminal {t.name} steps {t.steps} frames {t.frames} per event" ::
    summary "start" r.startup :: r.commands.map fun (name, _, e) => summary s!"on {name}" e

structure Session (t : Terminal) where
  regs : Vector Nat (namesOf t).length
  lines : List String
  stopped : Bool
  work : Nat
  frames : Nat
  safe : work ≤ t.steps ∧ frames ≤ t.frames

private def execute (e : Event t) (a : Nat) (regs : Vector Nat (namesOf t).length) :
    Session t :=
  let out := e.block.run a { regs }
  let h := e.block.safe a { regs }
  ⟨out.screen.regs, out.screen.output.reverse, out.screen.stopped, out.work, out.frames,
    Nat.le_trans h.1 e.fits.1, Nat.le_trans h.2 e.fits.2⟩

def startSession (r : Ready t) : Session t :=
  execute r.startup 0 ⟨(t.fields.map Prod.snd).toArray, by simp [namesOf]⟩

def respond (r : Ready t) (s : Session t) (line : String) : Except String (Session t) := do
  if s.stopped then throw "session has ended"
  let name :: args := (line.splitToList Char.isWhitespace).filter (!·.isEmpty)
    | throw "expected a command"
  if name == "quit" then
    unless args.isEmpty do throw "usage: quit"
    return ⟨s.regs, [], true, 0, 0, Nat.zero_le _, Nat.zero_le _⟩
  let some (_, param, event) := r.commands.find? (·.1 == name)
    | throw s!"unknown command '{name}'"
  match param, args with
  | none, [] => return execute event 0 s.regs
  | none, _ => throw s!"usage: {name}"
  | some p, [value] =>
    let some a := decimal? value | throw s!"expected a natural number for '{p}'"
    return execute event a s.regs
  | some p, _ => throw s!"usage: {name} {p}"

end V.Terminal
