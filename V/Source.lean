import V.Numeral
import V.Check
import V.Conservation

/-!
# Surface syntax for typed commands

A function consumes one context. The checker infers the context remaining
after the last instruction. Products split owners, sums demand both handlers,
and an iteration must return the same type it received. Only a closed main
can escape the compiler.
-/
namespace V.Source

open Store

private structure Token where
  line : Nat
  text : String
  deriving Inhabited

private def Token.error (t : Token) (msg : String) : String :=
  let label := if t.text.length > 64 then (t.text.take 64).toString ++ "…" else t.text
  s!"line {t.line} at '{label}': {msg}"

private def tokenize (source : String) : List Token :=
  let lines := ((source.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n"
  lines.zipIdx.flatMap fun (raw, i) =>
    let line := (raw.splitOn "//").headD ""
    let spaced := ["(", ")", "{", "}", ",", "|", ";"].foldl
      (fun s p => s.replace p (" " ++ p ++ " ")) (line.replace "\t" " ")
    ((spaced.splitOn " ").filter (!·.isEmpty)).map (⟨i+1, ·⟩)

private inductive Ty
  | unit | buffer | pending | saved
  | pair (a b : Ty)
  | sum (a b : Ty)
  deriving DecidableEq

private def Ty.denote : Ty → Type
  | .unit => Unit
  | .buffer => Buffer
  | .pending => Pending
  | .saved => Saved
  | .pair a b => a.denote × b.denote
  | .sum a b => Sum a.denote b.denote

private def Ty.name : Ty → String
  | .unit => "unit"
  | .buffer => "buffer"
  | .pending => "pending"
  | .saved => "saved"
  | .pair a b => s!"({a.name}, {b.name})"
  | .sum a b => s!"({a.name} | {b.name})"

private def Ty.size : Ty → Nat
  | .pair a b | .sum a b => 1 + a.size + b.size
  | _ => 1

private inductive Statement
  | simple (op : Token)
  | number (op : Token) (value : Nat)
  | inject (op : Token) (other : Ty)
  | call (name : Token)
  | focus (op : Token) (body : List Statement)
  | loop (op : Token) (n : Nat) (body : List Statement)
  | branch (op : Token) (left right : List Statement)

private structure Decl where
  name : Token
  input : Ty
  body : List Statement

private abbrev Parser := StateT (List Token) (Except String)

private def nextToken : Parser Token := do
  let t :: ts ← get | throw "unexpected end of file"
  set ts
  return t

private def accept (text : String) : Parser Bool := do
  if let t :: ts ← get then
    if t.text == text then
      set ts
      return true
  return false

private def expect (text : String) : Parser Unit := do
  let t ← nextToken
  unless t.text == text do throw (t.error s!"expected '{text}'")

private def identifier : Parser Token := do
  let t ← nextToken
  unless t.text.toList.head?.any (fun c => c.isAlpha || c == '_') &&
      t.text.toList.all (fun c => c.isAlphanum || c == '_') do
    throw (t.error "expected a name")
  return t

private def numeral : Parser Nat := do
  let t ← nextToken
  if t.text.length ≤ 10 then
    if let some n := decimal? t.text (separators := true) then
      if n < 2^32 then return n
  throw (t.error "expected an unsigned 32-bit decimal literal")

private def readTy : Nat → Parser Ty
  | 0 => throw "type nested too deeply"
  | depth+1 => do
    let t ← nextToken
    match t.text with
    | "unit" => return .unit
    | "buffer" => return .buffer
    | "pending" => return .pending
    | "saved" => return .saved
    | "(" =>
      let a ← readTy depth
      let pair ← accept ","
      unless pair do expect "|"
      let b ← readTy depth
      expect ")"
      return if pair then .pair a b else .sum a b
    | _ => throw (t.error "expected a type")

private def block : Nat → Parser (List Statement)
  | 0 => throw "block nested too deeply"
  | depth+1 => do
    expect "{"
    let mut rev := []
    for _ in [:257] do
      if ← accept "}" then return rev.reverse
      let op ← nextToken
      let stmt ← match op.text with
        | "first" | "second" => pure (.focus op (← block depth))
        | "repeat" => pure (.loop op (← numeral) (← block depth))
        | "match" => do
          expect "{"
          expect "left"
          let l ← block depth
          expect "right"
          let r ← block depth
          expect "}"
          pure (.branch op l r)
        | _ => do
          let stmt ← match op.text with
            | "call" => pure (.call (← identifier))
            | "left" | "right" => pure (.inject op (← readTy 32))
            | "reserve" | "push" | "tick" | "save" | "fill" | "testLen" | "loanGate" =>
              pure (.number op (← numeral))
            | _ => pure (.simple op)
          expect ";"
          pure stmt
      rev := stmt :: rev
    throw "block exceeds 256 statements"

private def declarations : Parser (List Decl) := do
  let mut rev := []
  for _ in [:129] do
    if (← get).isEmpty then return rev.reverse
    expect "fn"
    let name ← identifier
    expect "("
    let input ← if ← accept ")" then pure Ty.unit else do
      let t ← readTy 32
      expect ")"
      pure t
    let body ← block 32
    rev := ⟨name, input, body⟩ :: rev
  throw "more than 128 declarations"

private def Ty.measure : (t : Ty) → Static.Account t.denote
  | .unit => Static.unitSize
  | .buffer => Static.bufferSize
  | .pending => Static.pendingSize
  | .saved => Static.savedSize
  | .pair a b => Static.pair a.measure b.measure
  | .sum a b => Static.sum a.measure b.measure

private abbrev Code (a b : Ty) := Static.Block a.measure b.measure

/-- The two expansion counters bound the cost of processing the source. They
are separate from, and never deducted from, a program's resource allowance. -/
private structure Segment (input : Ty) where
  output : Ty
  code : Code input output
  ops : Nat
  words : Nat

private structure Binding where
  name : Token
  input : Ty
  body : Segment input

private abbrev Result (a : Ty) := Except String (Segment a)

private def useAs (t : Token) (actual expected : Ty) (body : Segment expected) :
    Result actual :=
  if eq : expected = actual then .ok (eq ▸ body)
  else .error (t.error s!"needs {expected.name}, found {actual.name}")

private def simple (a : Ty) (t : Token) : Result a :=
  match t.text with
  | "new" => useAs t a .unit ⟨.buffer, .prim .newBuffer, 1, 0⟩
  | "trim" => useAs t a .buffer ⟨.buffer, .prim .trim, 1, 0⟩
  | "cancel" => useAs t a .pending ⟨.buffer, .prim .cancel, 1, 0⟩
  | "drop" => useAs t a .buffer ⟨.unit, .prim .drop, 1, 0⟩
  | "fillSaved" => useAs t a (.pair .pending .saved) ⟨.buffer, .prim .fillSaved, 1, 0⟩
  | "release" => useAs t a .saved ⟨.unit, .prim .release, 1, 0⟩
  | "unit" => .ok ⟨.pair a .unit, .unit, 1, 0⟩
  | "ununit" => match a with
    | .pair x .unit => .ok ⟨x, .ununit, 1, 0⟩
    | _ => .error (t.error s!"needs (_, unit), found {a.name}")
  | "swap" => match a with
    | .pair x y => .ok ⟨.pair y x, .swap, 1, 0⟩
    | _ => .error (t.error s!"needs a pair, found {a.name}")
  | "dist" => match a with
    | .pair (.sum x y) z => .ok ⟨.sum (.pair x z) (.pair y z), .dist, 1, 0⟩
    | _ => .error (t.error s!"needs ((_ | _), _), found {a.name}")
  | "assoc" => match a with
    | .pair (.pair x y) z => .ok ⟨.pair x (.pair y z), .assoc, 1, 0⟩
    | _ => .error (t.error s!"needs ((_, _), _), found {a.name}")
  | _ => .error (t.error "unknown command")

private def number (a : Ty) (t : Token) (n : Nat) : Result a :=
  let x := BitVec.ofNat 32 n
  match t.text with
  | "push" => useAs t a .buffer ⟨.buffer, .prim (.push x), 1, 1⟩
  | "save" => useAs t a .unit ⟨.saved, .prim (.save x), 1, 0⟩
  | "fill" => useAs t a .pending ⟨.buffer, .prim (.fill x), 1, 0⟩
  | "reserve" => useAs t a .buffer ⟨.sum .pending .buffer, .prim (.reserve n), 1, n⟩
  | "loanGate" => useAs t a .buffer ⟨.buffer, .prim (.loanGate n), 1, 0⟩
  | "testLen" => useAs t a .buffer ⟨.sum .buffer .buffer, .prim (.testLen n), 1, 0⟩
  | "tick" => .ok ⟨a, .tick n, 1, 0⟩
  | _ => .error (t.error "unknown numeric command")

private abbrev Build := (a : Ty) → List Statement → Result a

private def step (table : List Binding) (build : Build) (a : Ty) : Statement → Result a
  | .simple op => simple a op
  | .number op n => number a op n
  | .inject op other =>
    if op.text == "left" then .ok ⟨.sum a other, .inl, 1, 0⟩
    else .ok ⟨.sum other a, .inr, 1, 0⟩
  | .call name =>
    match table.find? (·.name.text == name.text) with
    | none => .error (name.error "unknown function (calls require an earlier declaration)")
    | some f => useAs name a f.input { f.body with code := .call f.body.code, ops := f.body.ops + 1 }
  | .focus op xs => match a with
    | .pair x y => do
      if op.text == "first" then
        let p ← build x xs
        return ⟨.pair p.output y, .first p.code, p.ops+1, p.words⟩
      else
        let p ← build y xs
        return ⟨.pair x p.output, .second p.code, p.ops+1, p.words⟩
    | _ => .error (op.error s!"needs a pair, found {a.name}")
  | .loop op n xs => do
    let p ← build a xs
    if h : p.output = a then
      let body : Code a a := Eq.mp (congrArg (Code a) h) p.code
      return ⟨a, .loop n body, (p.ops+1) * max 1 n + 1, p.words*n⟩
    else throw (op.error s!"loop must restore {a.name}, found {p.output.name}")
  | .branch op left right => match a with
    | .sum x y => do
      let l ← build x left
      let r ← build y right
      if h : r.output = l.output then
        let other : Code y l.output := h ▸ r.code
        return ⟨l.output, .branch l.code other, 1+l.ops+r.ops, l.words+r.words⟩
      else throw (op.error s!"branches return {l.output.name} and {r.output.name}")
    | _ => .error (op.error s!"needs a sum, found {a.name}")

private def build (table : List Binding) : Nat → Build
  | 0 => fun _ _ => .error "block nested too deeply"
  | depth+1 => fun a statements => do
    let mut p : Segment a := ⟨a, .skip, 0, 0⟩
    for stmt in statements do
      let before := p
      let q ← step table (build table depth) before.output stmt
      if before.ops + q.ops > 2048 then throw "expanded program exceeds 2048 operations"
      if before.words + q.words > 4096 then throw "expanded program exceeds 4096 requested words"
      if q.output.size > 256 then throw "context exceeds 256 type nodes"
      p := ⟨q.output, .seq before.code q.code, before.ops+q.ops, before.words+q.words⟩
    return p

private def link (fns : List Decl) : Except String (Code .unit .unit) := do
  let mut table := []
  for d in fns do
    if table.any (fun f : Binding => f.name.text == d.name.text) then
      throw (d.name.error "duplicate declaration")
    if d.input.size > 256 then throw (d.name.error "input exceeds 256 type nodes")
    let body ← build table 32 d.input d.body
    table := ⟨d.name, d.input, body⟩ :: table
  let some main := table.find? (·.name.text == "main") | throw "missing main"
  let p ← useAs main.name .unit main.input main.body
  if h : p.output = .unit then
    return Eq.mp (congrArg (Code .unit) h) p.code
  else throw (main.name.error s!"main leaves {p.output.name}, expected unit")

def maxBytes := 65536

def check (src : String) : Except String (Static.Block Static.unitSize Static.unitSize) :=
  if src.utf8ByteSize > maxBytes then .error s!"source exceeds {maxBytes} bytes"
  else
    match declarations.run (tokenize src) with
    | .error msg => .error msg
    | .ok (fns, _) => link fns

def compile (src : String) : Except String (Prog Op Unit Unit) :=
  (check src).map Static.Block.code

/-- The static checker examines the same program that the concrete admission
machine receives. Funding its quote suffices for all gates, with cells and
frames restored on exit. This statement begins at successful elaboration. -/
theorem check_sound {src : String} {p : Static.Block Static.unitSize Static.unitSize}
    {b : Budget} (checked : check src = .ok p) (funded : p.check b = true) :
    compile src = .ok p.code ∧
    let r := p.code.run sem () b.cells
    let final := r.2.remaining b
    p.code.attempt sem () b = .ok r ∧ r.2.Fits b ∧
      final.cells = b.cells ∧ final.frames = b.frames ∧
      final.steps ≤ b.steps ∧ (final.steps : Int) + r.2.steps.net = b.steps := by
  have admitted := p.check_sound b funded
  have fits := ((Prog.admit_iff Store.valid _ _ _ _).mp admitted).2
  refine ⟨by rw [compile, checked]; rfl, ?_, fits, p.settled b _ admitted⟩
  unfold Prog.admit at admitted
  cases h : p.code.attempt sem () b <;> simp_all [Except.toOption]

end V.Source
