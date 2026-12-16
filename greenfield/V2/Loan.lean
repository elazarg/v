import V2.Loan.Compare
import V2.Loan.Control
import V2.Loan.Isolation
import V2.Loan.Safety

/-!
# Elaboration of fixed-length source kernels

Only word locals may change. A checked index is an immutable word tied to
one array, introduced on a successful branch. A mutable element visit hides
the target until the word is written back. A call must resolve to an earlier
kernel and cannot pass the target to a reader position.
-/

namespace V2.Loan
open Scalar Scalar.Parse

namespace Elab

structure Context where
  helpers : List Helper
  earlier : List Func
  target : String
  readers : List String
  returnsWord : Bool
  vars : List String
  groups : List String := []
  immutable : List String := []
  indices : List (String × Input) := []
  widths : List (String × Nat) := []
  nonempty : List Input := []
  edges : List String := []
  loop : Option Loop := none
  locked : Bool := false

def Context.fresh (ctx : Context) (key : String) : Parser Unit := do
  if key == ctx.target || ctx.readers.contains key || ctx.vars.contains key ||
      ctx.immutable.contains key || ctx.groups.contains key then
    throw s!"'{key}' is already in scope"

def Context.destination (ctx : Context) : Parser String := do
  let key ← path (← name)
  unless ctx.vars.contains key do throw s!"'{key}' is not a mutable word"
  return key

def Context.expr (ctx : Context) : Parser Expr :=
  let sizes := (ctx.target :: ctx.readers).map fun a => "len(" ++ a ++ ")"
  expression ctx.helpers (ctx.vars ++ ctx.immutable ++ sizes)

def Context.array (ctx : Context) : Parser Input := do
  let a ← name
  if a == ctx.target then
    if ctx.locked then throw s!"'{a}' is lent to the current element"
    return .target
  let some slot := ctx.readers.findIdx? (· == a) | throw s!"unknown array '{a}'"
  return .reader slot

def Context.length (ctx : Context) : Parser Input := do
  expect "len"
  expect "("
  let src ← ctx.array
  expect ")"
  return src

def Context.index (ctx : Context) (src : Input) : Parser Index := do
  let i ← pop
  if i == "0" && ctx.nonempty.contains src then return .zero
  unless ctx.indices.lookup i == some src do
    throw s!"'{i}' needs a checked index for this array"
  return .checked i

/-- Natural affine arithmetic over a single checked position. Nonlinear
terms and unrelated indices must go through an explicit index test. -/
private structure Linear where
  key : String
  stride : Nat
  offset : Nat

private def linear : Expr → Option Linear
  | .var x => some ⟨x,1,0⟩
  | .lit x => some ⟨"",0,x.toNat⟩
  | .bin .add l r => do
    let a ← linear l
    let b ← linear r
    guard (a.key.isEmpty || b.key.isEmpty || a.key == b.key)
    return ⟨if a.key.isEmpty then b.key else a.key, a.stride + b.stride, a.offset + b.offset⟩
  | .bin .mul l r => do
    let a ← linear l
    let b ← linear r
    guard (a.key.isEmpty || b.key.isEmpty)
    return ⟨if a.key.isEmpty then b.key else a.key,
      a.offset*b.stride + a.stride*b.offset, a.offset*b.offset⟩
  | _ => none

def Context.address (ctx : Context) (src : Input) : Parser Index := do
  let size := match src with
    | .target => ctx.target
    | .reader slot => ctx.readers.getD slot ""
  let (reverse, expr) ← match ← ctx.expr with
    | .bin .sub (.bin .sub (.var field) (.lit one)) e => do
      unless field == "len(" ++ size ++ ")" && one == 1 do
        throw "a reflected index must be measured from the last position of this array"
      pure (true, e)
    | e => pure (false, e)
  let some a := linear expr | throw "expected an affine address on a checked index"
  if a.key.isEmpty && a.offset == 0 && ctx.nonempty.contains src && !reverse then return .zero
  unless ctx.indices.lookup a.key == some src do
    throw s!"'{a.key}' needs a checked index for this array"
  if a.stride == 1 && a.offset == 0 && !reverse then return .checked a.key
  let width := (ctx.widths.lookup a.key).getD 1
  if h : a.stride ≤ width ∧ a.offset < width then
    return .derived src a.key ⟨width, a.stride, a.offset, reverse, h.1, h.2⟩
  throw s!"address exceeds group width {width}, use an explicit index test"

def Context.cell (ctx : Context) (write : Bool) : Parser (Input × Index) := do
  let src ← ctx.array
  if write && src != .target then throw "cannot write through a read-only array"
  expect "["
  let i ← ctx.address src
  expect "]"
  return (src, i)

def Context.bindIndex (ctx : Context) (src : Input) (key : String) : Context :=
  {ctx with immutable := key :: ctx.immutable, indices := (key, src) :: ctx.indices,
            nonempty := src :: ctx.nonempty}

def Context.test (ctx : Context) (checked : Bool) : Parser (Test × Context) := do
  unless checked do return (.word (← ctx.expr), ctx)
  let i ← name
  ctx.fresh i
  expect "="
  let e ← ctx.expr
  if ← accept "in" then
    let src ← ctx.array
    return (.index i e src none, ctx.bindIndex src i)
  let some ⟨src, .walk d _⟩ := ctx.loop | throw "an index check requires 'in <array>'"
  let inner := ctx.bindIndex src i
  return (.index i e src (some d), {inner with edges := i :: inner.edges})

def Context.loopHeader (ctx : Context) (keyword : String) : Parser (Loop × Context) := do
  let inner := { ctx with edges := [] }
  if keyword == "repeat" then
    if let t :: rest ← get then
      if let some k := word? t then
        set rest
        return (⟨.target, .fixed k.toNat⟩, inner)
    if ← accept "bits" then
      expect "("
      let src ← ctx.length
      expect ")"
      return (⟨src, .bits⟩, inner)
    return (⟨← ctx.length, .count⟩, inner)
  let key ← name
  ctx.fresh key
  expect "in"
  if keyword == "for" then
    if ← accept "0" then
      expect ".."
      let src ← ctx.length
      let mut width := 1
      if ← accept "/" then
        let some w := word? (← pop) | throw "expected a group width"
        if w == 0 then throw "group width must be positive"
        width := w.toNat
      let scope := inner.bindIndex src key
      return (⟨src, .forward key width⟩, {scope with widths := (key,width) :: scope.widths})
    let backward ← accept "reverse"
    if backward then
      if ← accept "1" then
        expect ".."
        let src ← ctx.length
        return (⟨src, .reverse key⟩, inner.bindIndex src key)
    let src ← ctx.array
    let cap ← if ← accept "limit" then pure (some (← ctx.expr)) else pure none
    let mode := Mode.each key backward cap
    if src == .target then
      return (⟨src, mode⟩, {inner with vars := key :: ctx.vars, locked := true})
    return (⟨src, mode⟩, {inner with immutable := key :: ctx.immutable})
  let src ← ctx.array
  let dir := if keyword == "ascend" then Direction.up else .down
  return (⟨src, .walk dir key⟩, inner.bindIndex src key)

def Context.call (ctx : Context) : Parser Block := do
  let fn ← path (← name)
  let some f := ctx.earlier.find? (·.name == fn) | throw s!"unknown earlier kernel '{fn}'"
  expect "("
  unless (← ctx.array) == .target do throw "kernel call requires the mutable array"
  let mut finish := none
  if ← accept "[" then
    expect "0"
    expect ".."
    finish := some (← ctx.index .target)
    expect "]"
  let mut readers := []
  for formal in f.readers do
    expect ","
    let .reader slot ← ctx.array | throw "the mutable array cannot alias a reader"
    readers := (formal, slot) :: readers
  let mut args := []
  for _ in f.params do
    expect ","
    args := (← ctx.expr) :: args
  expect ")"
  let mut dest := none
  if ← accept "into" then
    unless f.returnsWord do throw s!"'{fn}' does not return a word"
    dest := some (← ctx.destination)
  let call := Call.mk f.target readers.reverse f.params (.ofList args.reverse) finish dest
  return .inlineCall call f.body

def Context.simple (ctx : Context) (op : String) : Parser (Block × Context) := do
  match op with
  | "let" =>
    let key ← path (← name)
    ctx.fresh key
    expect "="
    return (.act (.assign key (← ctx.expr)), {ctx with vars := key :: ctx.vars})
  | "set" =>
    let key ← ctx.destination
    expect "="
    return (.act (.assign key (← ctx.expr)), ctx)
  | "load" =>
    let (src,i) ← ctx.cell false
    expect "into"
    return (.act (.load (← ctx.destination) src i), ctx)
  | "store" =>
    let (_,i) ← ctx.cell true
    return (.act (.store i (← ctx.expr)), ctx)
  | "swap" =>
    let (_,i) ← ctx.cell true
    let (_,j) ← ctx.cell true
    return (.act (.swap i j), ctx)
  | "partition" =>
    let item ← name
    ctx.fresh item
    expect "in"
    let src ← ctx.array
    expect "while"
    let inner := {ctx with immutable := item :: ctx.immutable}
    let test ← inner.expr
    expect "into"
    return (.partition ⟨src,item,test,← ctx.destination⟩, ctx)
  | "break" =>
    if ctx.loop.isNone then throw "'break' requires a loop"
    return (.act .stop, ctx)
  | "next" =>
    let some loop := ctx.loop | throw "'next' requires a loop"
    if let .walk .. := loop.mode then
      let edge ← name
      unless ctx.edges.contains edge do throw "a heap successor must be a checked edge"
      return (.act (.move (.checked edge)), ctx)
    return (.act .next, ctx)
  | "return" =>
    if ctx.returnsWord then return (.act (.ret (some (← ctx.expr))), ctx)
    return (.act (.ret none), ctx)
  | "call" => return (← ctx.call, ctx)
  | _ => throw s!"unexpected fixed-length kernel statement '{op}'"

private def statement (sub : Context → Parser Block) (ctx : Context) : Parser (Block × Context) := do
  let op ← pop
  match op with
  | "state" =>
    let key ← name
    ctx.fresh key
    expect "{"
    let mut scope := {ctx with groups := key :: ctx.groups}
    let mut assignments := Block.skip
    for _ in [:256] do
      let field := key ++ "." ++ (← name)
      scope.fresh field
      expect "="
      assignments := .seq assignments (.act (.assign field (← scope.expr)))
      scope := {scope with vars := field :: scope.vars}
      expect ";"
      if ← accept "}" then return (assignments, scope)
    throw "more than 256 fields in local state"
  | "if" | "index" =>
    let checked ← if op == "index" then pure true else accept "index"
    let (test, inner) ← ctx.test checked
    let yes ← sub inner
    let no ← if ← accept "else" then sub ctx else pure .skip
    return (.branch test yes no, ctx)
  | "for" | "repeat" | "ascend" | "descend" =>
    let (kind, inner) ← ctx.loopHeader op
    let body ← sub {inner with loop := some kind}
    return (.loop kind body, ctx)
  | _ =>
    let stmt ← ctx.simple op
    expect ";"
    return stmt

private def weight : Block → Nat
  | .skip => 0
  | .act .. | .partition _ => 1
  | .seq a b => weight a + weight b
  | .branch _ a b => 1 + weight a + weight b
  | .loop _ x | .inlineCall _ x => 1 + weight x

/-- Moving a continuation into the successful arm of an index test
extends that binder's scope. If a later declaration reuses the name,
keep those continuations outside. The final certificate is checked
independently of this choice. -/
private def joinStatements (ctx : Context) (last : Block) (more : List Block) : Block :=
  let optimized := more.foldl (fun tail stmt => stmt.follow tail) last
  let bounds := ctx.indices.map fun (x,src) => Binding.mk x src ((ctx.widths.lookup x).getD 1)
  if optimized.indexOK bounds then optimized else
    more.foldl (fun tail stmt =>
      match stmt with
      | .branch (.index ..) _ _ => .seq stmt tail
      | _ => stmt.follow tail) last

private def block : Nat → Context → Parser Block
  | 0, _ => throw "kernel nested too deeply"
  | depth+1, ctx => do
    expect "{"
    let mut current := ctx
    let mut out : List Block := []
    let mut total := 0
    for _ in [:2049] do
      if ← accept "}" then
        let last :: more := out | return .skip
        return joinStatements ctx last more
      let (stmt, after) ← statement (block depth) current
      total := total + weight stmt
      if total > 2048 then throw "expanded kernel exceeds 2048 operations"
      current := after
      out := stmt :: out
    throw "too many statements in kernel"

private def returns : Block → Bool
  | .act (.ret (some _)) => true
  | .seq a b => returns a || returns b
  | .branch _ a b => returns a && returns b
  | _ => false

private def factor (nested : Parser Bound) : Parser Bound := do
  match ← pop with
  | "n" => return .size
  | "bits" =>
    expect "("
    expect "n"
    expect ")"
    return .depth
  | "(" =>
    let b ← nested
    expect ")"
    return b
  | t =>
    unless t.utf8ByteSize ≤ 20 && t.toList.all Char.isDigit do
      throw s!"expected a nonnegative coefficient, n or bits(n), found '{t}'"
    let some k := t.toNat? | throw "invalid step coefficient"
    return .lit k

private def productTerm (nested : Parser Bound) : Parser Bound := do
  let mut b ← factor nested
  for _ in [:64] do
    unless ← accept "*" do return b
    b := .mul b (← factor nested)
  throw "more than 64 factors in a step bound"

private def polynomial : Nat → Parser Bound
  | 0 => throw "step bound nested too deeply"
  | depth+1 => do
    let term := productTerm (polynomial depth)
    let mut b ← term
    for _ in [:128] do
      unless ← accept "+" do return b
      b := .add b (← term)
    throw "more than 128 terms in a step bound"

/-- Parse the expression following `steps at_most`. -/
def ceiling : Parser Bound := do
  let b ← polynomial 32
  unless Compare.affordable b do throw "step bound exceeds polynomial comparison work limit"
  return b

private def failure (f : Func) (b : Bound) : String :=
  let msg := s!"cannot prove '{f.name}' step estimate {f.formula} ≤ {b}"
  match (List.range 9).find? (fun i => f.cost i > b.eval i) with
  | some i => s!"{msg} (at n={i}, estimate {f.cost i} exceeds {b.eval i})"
  | none => msg ++ " by coefficient comparison"

def function (helpers : List Helper) (earlier : List Func) : Parser Func := do
  let fn ← name
  if earlier.any (·.name == fn) || helpers.any (·.name == fn) then
    throw s!"duplicate function '{fn}'"
  expect "("
  expect "mut"
  expect "array"
  let target ← name
  let mut readers := []
  let mut params := []
  for _ in [:64] do
    unless ← accept "," do break
    let kind ← pop
    let key ← name
    if key == target || readers.contains key || params.contains key then
      throw s!"duplicate parameter '{key}'"
    match kind with
    | "array" =>
      unless params.isEmpty do throw "readers must precede word parameters"
      readers := key :: readers
    | "word" => params := key :: params
    | _ => throw "expected a reader array or word parameter"
  expect ")"
  let returnsWord ← accept "returns"
  if returnsWord then expect "word"
  let mut budget := none
  if ← accept "steps" then
    unless ← accept "infer" do
      expect "at_most"
      budget := some (← ceiling)
  let ctx : Context := { helpers, earlier, target, readers := readers.reverse,
                          returnsWord, vars := params.reverse }
  let body ← block 32 ctx
  if returnsWord && !returns body then throw s!"'{fn}' must return a word on every path"
  let f ← if h : body.indexOK [] then
    pure (Func.mk fn target ctx.readers ctx.vars returnsWord body h)
  else throw s!"'{fn}' has an uncertified array access"
  if let some b := budget then
    unless fits f b do throw (failure f b)
  return f

end Elab

/-- Read a fixed-length kernel after the `fn` token, leaving the next declaration. -/
def parse (helpers : List Helper) (earlier : List Func) (tokens : List String) :
    Except String (Func × List String) :=
  (Elab.function helpers earlier).run tokens

end V2.Loan
