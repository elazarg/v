import V.Library
import V.Pipe
import RV32.IR

namespace RV32
open V

private structure Context where
  words : WordEnv
  symbols : List (Nat × String)
  vars : List String
  region : Option String := none
  probes : List String := []
  item : Option String := none

private def index [BEq α] (xs : List α) (x : α) (what : String) : Except String Nat := do
  let some i := xs.findIdx? (· == x) | throw s!"unresolved {what}"
  return i

private def Context.place (c : Context) (x : String) : Except String Place := do
  if c.item == some x then return .element (c.probes.length - 1)
  return .slot (← index c.vars x s!"word '{x}'")

private def literal (n : Nat) : Except String Term := return .lit (← Borrow.wordLiteral n)

private partial def term (c : Context) : Expr → Except String Term
  | .var x => return .read (← c.place x)
  | .lit n => literal n
  | .bin op x y => return .bin op (← term c x) (← term c y)
  | .compare op x y => return .cmp op (← term c x) (← term c y)
  | .select p x y => return .choose (← term c p) (← term c x) (← term c y)
  | .min x y => return .min (← term c x) (← term c y)
  | .invoke name args _ => do
    let some (unit, _) := c.words[name]? | throw s!"missing word helper '{name}'"
    let i ← index c.symbols (unit, name) s!"helper '{name}'"
    return .call i (← args.mapM (term c))
  | .length _ => throw "native expressions require words"

private def Context.address (c : Context) (a : String) (i : IndexExpr) : Except String Place := do
  unless c.region == some a do throw "address outside the active loan"
  let .var x := i | throw "native memory access needs a checked address"
  return .element (← index c.probes x s!"checked address '{x}'")

private def Context.enter (c : Context) (x a : String) : Except String Context := do
  unless c.region == some a && !c.probes.contains x do throw "invalid probe scope"
  return {c with probes := c.probes ++ [x]}

private def edit (c : Context) : IndexStmt → Except String Stmt
  | .load a i x => return .assign (← c.place x) (.read (← c.address a i))
  | .store a i v => return .assign (← c.address a i) (← term c v)
  | .set x v => return .assign (← c.place x) (← term c v)
  | .swap .. => throw "swap is outside the native subset"
  | .call .. => throw "indexed array calls are outside the native subset"

private def path (c : Context) : CheckedBlock → Except String (List Stmt)
  | .done => return []
  | .step op next => return (← edit c op) :: (← path c next)
  | .branch p y n next => return .branch (← term c p) (← path c y) (← path c n) :: (← path c next)
  | .probe x (offset, a) y n next => do
    let hit ← c.enter x a
    return .probe (← term c offset) (← path hit y) (← path c n) :: (← path c next)
  | _ => throw "unsupported control flow in a checked index block"

private def result (c : Context) (e : Option Expr) : Except String Stmt := do
  return .ret (← term c (e.getD (.lit 0)))

private def arg (c : Context) : OwnArg → Except String Term
  | .var x => return .read (← c.place x)
  | .lit n => literal n

private partial def block (c : Context) (body : List ArrayStmt) : Except String (List Stmt) :=
  body.mapM fun s => do
    match s with
    | .guardEq x v r =>
      return .branch (.cmp .eq (.read (← c.place x)) (← literal v)) [← result c r] []
    | .branch p y n => return .branch (← term c p) (← block c y) (← block c n)
    | .atIndex x a offset y n =>
      let hit ← c.enter x a
      return .probe (← term c offset) (← path hit y) (← path c n)
    | .each name a body reverse limit =>
      let inner ← c.enter name a
      let extent ← match limit with
        | some e => do pure (Extent.limit (← arg c e))
        | none => pure Extent.all
      return .scan reverse extent (← block { inner with item := some name } body)
    | .indexed name a d body =>
      let inner ← c.enter name a
      unless d > 0 && d < radix do throw "native scan needs a positive word divisor"
      return .scan false (.divided d) (← body.mapM (edit inner))
    | .mac x m carry => return .mac (← c.place x) (← c.place m) (← c.place carry)
    | .set x v => return .assign (← c.place x) (← term c v)
    | .ret r => result c r
    | _ => throw "expected a fixed edit, a branch or a return"

private def kernel (ctx : Context) (name : String) (locals : List (String × Expr))
    (body : List ArrayStmt) (steps : Nat × Nat) : Except String Kernel := do
  let mut c := ctx
  let mut init := []
  for (x, e) in locals do
    init := Stmt.assign (.slot c.vars.length) (← term c e) :: init
    c := { c with vars := c.vars ++ [x] }
  return ⟨name, ctx.vars.length, c.vars.length, init.reverse ++ (← block c body), steps⟩

private def side : List Bool → Except String Side
  | [false] => .ok .state
  | [true] => .ok .output
  | _ => .error "expected a loan of one of the two buffers"

private def tag : String → Except String Tag
  | "Read" => .ok .read
  | "Write" => .ok .write
  | "Reject" => .ok .reject
  | "End" => .ok .endSession
  | t => .error s!"unsupported exit '{t}'"

private def route (c : Context) (edits : List String) : List OwnStmt → Except String Route
  | .owners .. :: next => route c edits next
  | [.wrap _ label] => return .exit (← tag label)
  | [.branch test yes no] => return .branch (← term c test) (← route c edits yes) (← route c edits no)
  | .word x v :: next => return .bind (← term c v) (← route {c with vars := c.vars ++ [x]} edits next)
  | .borrowInto p f xs x :: next => do
    let i ← index edits f s!"edit '{f}'"
    return .lend (← side p) i (← xs.mapM (arg c)) true (← route {c with vars := c.vars ++ [x]} edits next)
  | .focus b [.borrow f xs] :: next => do
    let i ← index edits f s!"edit '{f}'"
    return .lend (← side [b]) i (← xs.mapM (arg c)) false (← route c edits next)
  | _ => .error "expected a direct loan, a word binding, a terminal branch or a pipe exit"
termination_by body => sizeOf body

private def envAt (b : Library.Bundle) (file : String) : Except String WordEnv := do
  let some u := b.units.find? (·.path.toString == file) | throw "missing module source"
  return u.scope.words

/-- Use the same linked bundle for admission, lowering and the reference.
    Module ordinals are the identities used by WordEnv, including re-exports. -/
def lower (b : Library.Bundle) (entry : String) (width : Nat) : Except String (Image × Pipe.Plan) := do
  unless 0 < width && width ≤ 65535 do throw "invalid pipe width"
  let table ← Borrow.link b.pool
  let plan ← Pipe.estimate (← Pipe.linkTable table entry none none) width
  unless plan.handler.input.input == .pair .array .array && plan.cells == width + 6 do
    throw "expected two fixed buffers and no scratch space"
  let some owner := b.pool.owners.find? (·.name == entry) | throw "missing entry"
  let mut symbols := []
  let mut words := #[]
  for u in b.units do
    for fn in u.source.words do
      let some (unit, code) := u.scope.words[fn.name]? | throw "missing word body"
      let ctx : Context := ⟨u.scope.words, symbols, fn.params, none, [], none⟩
      let k ← kernel ctx fn.name fn.locals fn.body (code.cost, code.cost)
      symbols := symbols ++ [(unit, fn.name)]
      words := words.push k
  let mut edits := #[]
  for f in b.pool.functions do
    let some linked := table.functions.find? (·.decl.name == f.name)
      | throw s!"{f.name}: streams are outside the native subset"
    let .fixed body := linked.impl | throw s!"{f.name}: native edits cannot grow"
    let ctx : Context := ⟨← envAt b f.source.path, symbols, f.params, some f.array, [], none⟩
    let k ← (kernel ctx f.name f.locals f.body (body.bound.eval 4, body.bound.eval width)).mapError
      fun msg => s!"{f.name}: {msg}"
    edits := edits.push k
  let ctx : Context := ⟨← envAt b owner.source.path, symbols, owner.params, none, [], none⟩
  let router ← route ctx (b.pool.functions.map ArrayFn.name) owner.body
  return (⟨entry, words, edits, router, width, plan.grant, plan.frames, plan.totalCells⟩, plan)

end RV32
