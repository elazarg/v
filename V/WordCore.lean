import V.Symbolic
import V.PathControl
import V.ArrayControl

namespace V.WordCore

open Core Borrow
open Symbolic (Change Test prove)

/-- A range certificate concerns the returned word, independently of time.
    Unknown expressions still have the word machine's universal bound. -/
structure Value (k : Nat) where
  code : Code (Vector Word k) Word
  upper : Nat
  valid : ∀ x, (code.run x).val.val ≤ upper
  explain : Symbolic.Explain fun x => (code.run x).val

namespace Value

def slot (i : Fin k) : Value k :=
  ⟨.pure (fun x => x[i]) 1, radix - 1, fun x => Nat.le_sub_one_of_lt x[i].isLt,
    prove (.arg i) fun _ => rfl⟩

def literal (n : Nat) : Except String (Value k) :=
  (wordLiteral n).map fun w =>
    ⟨.pure (fun _ => w) 1, w.val, fun _ => Nat.le_refl _, prove (.lit w) fun _ => rfl⟩

/-- Wrapping can only decrease the natural sum or product. A subtraction
    can underflow, while even remainder by zero never exceeds the dividend. -/
private def bound (op : Bin) (x y : Nat) : Nat :=
  match op with
  | .add => min (radix - 1) (x + y)
  | .mul => min (radix - 1) (x * y)
  | .sub => radix - 1
  | .div | .mod => x

private theorem bounded (op : Bin) (x y : Word) (hx : x.val ≤ a) (hy : y.val ≤ b) :
    (op.evalWord x y).val ≤ bound op a b := by
  have fits := Nat.le_sub_one_of_lt (op.evalWord x y).isLt
  cases op with
  | add => exact Nat.le_min.mpr ⟨fits, Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add hx hy)⟩
  | mul => exact Nat.le_min.mpr ⟨fits, Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul hx hy)⟩
  | sub => exact fits
  | div => exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans (Nat.div_le_self ..) hx)
  | mod => exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans (Nat.mod_le ..) hx)

def binary (op : Bin) (a b : Value k) : Value k :=
  ⟨(a.code.fork b.code).seq (.pure (fun (x, y) => op.evalWord x y) 1),
    bound op a.upper b.upper, fun x =>
      bounded op (a.code.run x).val (b.code.run x).val (a.valid x) (b.valid x), do
      let x ← a.explain
      let y ← b.explain
      prove (.bin op x.val y.val) fun xs => by
        simp only [WordTerm.eval, x.property, y.property]; rfl⟩

def compare (op : Cmp) (a b : Value k) : Value k :=
  ⟨(a.code.fork b.code).seq (.pure (fun (x, y) => op.evalWord x y) 1),
    1, fun _ => op.evalWord_le .., do
      let x ← a.explain
      let y ← b.explain
      prove (.cmp op x.val y.val) fun xs => by
        simp only [WordTerm.eval, x.property, y.property]; rfl⟩

def minimum (a b : Value k) : Value k :=
  ⟨(a.code.fork b.code).seq (.pure (fun (x, y) => min x y) 1),
    min a.upper b.upper, fun x => Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) (a.valid x),
      Nat.le_trans (Nat.min_le_right ..) (b.valid x)⟩, do
      let x ← a.explain
      let y ← b.explain
      prove (.minimum x.val y.val) fun xs => by
        simp only [WordTerm.eval, x.property, y.property]; rfl⟩

/-- Unlike control flow, select evaluates both alternatives. -/
def select (test a b : Value k) : Value k :=
  ⟨((test.code.fork a.code).fork b.code).seq
      (.pure (fun ((t, x), y) => Word.select t x y) 1),
    max a.upper b.upper, fun x => by
      change (Word.select (test.code.run x).val (a.code.run x).val (b.code.run x).val).val ≤ _
      unfold Word.select
      split
      · exact Nat.le_trans (a.valid x) (Nat.le_max_left ..)
      · exact Nat.le_trans (b.valid x) (Nat.le_max_right ..), do
      let t ← test.explain
      let x ← a.explain
      let y ← b.explain
      prove (.choose t.val x.val y.val) fun xs => by
        simp only [WordTerm.eval, t.property, x.property, y.property]; rfl⟩

def branch (test : Test k) (a b : Value k) : Value k :=
  ⟨.branch test.code a.code b.code, max a.upper b.upper, fun x => by
    simp only [Code.branch, Timed.bind]
    split
    · exact Nat.le_trans (a.valid x) (Nat.le_max_left ..)
    · exact Nat.le_trans (b.valid x) (Nat.le_max_right ..), do
      let t ← test.derive
      let y ← a.explain
      let n ← b.explain
      prove (.choose t.val y.val n.val) fun xs => by
        simp only [WordTerm.eval, Word.select, t.property, y.property, n.property,
          Symbolic.branch_val]⟩

def after (before : Change j k) (v : Value k) : Value j :=
  ⟨before.code.seq v.code, v.upper, fun x => v.valid (before.code.run x).val, do
    let t ← v.explain
    let r ← before.pull t.val
    return ⟨r.val, fun xs => (r.property xs).trans (t.property _)⟩⟩

def arguments (args : List (Value k)) :
    Code (Vector Word k) { xs : List Word // xs.length = args.length } :=
  match args with
  | [] => .pure (fun _ => ⟨[], rfl⟩) 0
  | a :: rest =>
    (a.code.fork (arguments rest)).seq
      (.pure (fun (w, ws) => ⟨w :: ws.val, by simp [ws.property]⟩) 0)

private def explainArgs (args : List (Value k)) :
    Symbolic.Check { ts : List (WordTerm k) // ts.length = args.length ∧
      ∀ xs, ts.map (WordTerm.eval xs) = ((arguments args).run xs).val.val } :=
  match args with
  | [] => pure ⟨[], rfl, fun _ => rfl⟩
  | a :: rest => do
    let t ← a.explain
    let r ← explainArgs rest
    return ⟨t.val :: r.val, by simp [r.property.1], fun xs => by
      simp only [List.map_cons, t.property, r.property.2]; rfl⟩

/-- Arguments are evaluated once in the caller. Only the published contract
    crosses the call boundary, even when a private bound is tighter. -/
def invoke (f : WordCode) (args : Vector (Value k) f.params.length) : Value k :=
  let pack := (arguments args.toList).seq (Code.pure (fun xs =>
    (⟨xs.val.toArray, by simp [xs.property]⟩ : Vector Word f.params.length)) 0)
  let call : Code _ _ := ⟨f.cost, f.variableCost, f.run, .call f.interpret, f.adequate⟩
  ⟨pack.seq call, f.resultCap.getD (radix - 1), fun _ => f.within _, do
    match published : f.resultEq with
    | none => throw "called word function has no exact result contract"
    | some spec =>
      let actual ← explainArgs args.toList
      let ts : Vector (WordTerm k) f.params.length :=
        ⟨actual.val.toArray, by simp [actual.property.1]⟩
      prove (spec.subst ts) fun xs => by
        rw [WordTerm.eval_subst, ← f.correct spec published]
        simp only [ts, Vector.map_mk, List.map_toArray, actual.property.2]; rfl⟩

end Value

abbrev Frame (names : List String) := Vector Word names.length

def context (names : List String) : ScalarContext (Value names.length) (Value names.length) := {
    literal := Value.literal
    variableRef name := (wordSlot names name).map Value.slot
    length _ := throw "length requires a count expression"
    minimum := Value.minimum
    quotient x d := do return .binary .div x (← Value.literal d)
    asWord := .ok
    binary := Value.binary
    compare := Value.compare
    select := Value.select
    invoke := Value.invoke }

def expression (names : List String) (e : Expr) : Except String (Value names.length) :=
  e.scalar (context names)

/-- A direct comparison between one slot and an immediate can be tested
    in a single step. No arithmetic, calls or nested expressions qualify. -/
def direct : Expr → Bool
  | .compare _ (.var _) (.lit _) | .compare _ (.lit _) (.var _) => true
  | _ => false

def condition (names : List String) (e : Expr) : Except String (Test names.length) := do
  let v ← expression names e
  let test := fun xs => (v.code.run xs).val.val != 0
  let explanation : Symbolic.Check { t : WordTerm names.length // ∀ xs, ((t.eval xs).val != 0) = test xs } := do
    let t ← v.explain
    return ⟨t.val, fun xs => by rw [t.property]⟩
  if direct e then return ⟨.pure test 1, explanation⟩
  return ⟨v.code.seq (.pure (fun w => w.val != 0) 1), explanation⟩

structure Context (params : List String) where
  names : List String
  init : Change params.length names.length

def push (ctx : Context params) (name : String) (e : Expr) : Except String (Context params) := do
  if params.contains (wordRoot name) || ctx.names.contains name then
    throw s!"local '{name}' shadows an existing binding"
  let v ← expression ctx.names e
  let add := (Code.pure id 0).fork v.code
  return ⟨ctx.names ++ [name],
    ctx.init.seq ⟨add.seq (.pure (fun (xs, w) => (xs.push w).cast (by simp)) 1), fun t => do
      let w ← v.explain
      prove (t.subst (((Symbolic.vars _).push w.val).cast (by simp))) fun xs => by
        simp only [WordTerm.eval_subst, Symbolic.map_cast, Vector.map_push,
          Symbolic.eval_vars, w.property]; rfl⟩⟩

def assign (ctx : Context params) (name : String) (e : Expr) :
    Except String (Change ctx.names.length ctx.names.length) := do
  (wordSlot ctx.names name).bind fun i => do
    if params.contains name then throw s!"cannot assign read-only word parameter '{name}'"
    let v ← expression ctx.names e
    return ⟨((Code.pure id 0).fork v.code).seq (.pure (fun (xs, w) => xs.set i.val w i.isLt) 1),
      fun t => do
        let w ← v.explain
        prove (t.subst ((Symbolic.vars _).set i.val w.val i.isLt)) fun xs => by
          simp only [WordTerm.eval_subst, Vector.map_set, Symbolic.eval_vars, w.property]; rfl⟩

def limit : RepeatBound → Except String Nat
  | .fixed n => .ok n
  | _ => .error "a word repeat requires a literal visit limit"

abbrev Visit (ctx : Context params) := Symbolic.Visit ctx.names.length

/-- The same path compiler handles words, indexed visits, tree walks and
    amortized scans. A word-only frame has no address domains to bind. -/
def visitRules (ctx : Context params) :
    PathControl.Lowering (D := Empty) (Expr × String) Unit (fun _ => Visit ctx) where
  finish := .ok (.exit true)
  stop := .exit false
  advance _ _ := .ok (.exit true)
  step _ op := do
    let .set name value := op | throw "array operations are unavailable in a pure word repeat"
    let edit ← assign ctx name value
    return fun tail => .ok (tail.prepend edit)
  branch test := do return Symbolic.Visit.branch (← condition ctx.names test)
  probe _ := .error "array operations are unavailable in a pure word repeat"
  weaken := id
  nest bound body rest := (limit bound).map fun n => rest.prepend (body.loop n)

def rules (ctx : Context params) : ControlRules (Value ctx.names.length) where
  exit e := do
    let some e := e | throw "expected a word after 'return'"
    let v ← expression ctx.names e
    return ⟨v.code.seq (.pure id 1), v.upper, v.valid, v.explain⟩
  test e := do return Value.branch (← condition ctx.names e)
  immediate name n := do
    (wordSlot ctx.names name).bind fun i =>
    (wordLiteral n).map fun target => Value.branch
      ⟨.pure (fun xs => xs[i] == target) 1, pure ⟨.cmp .eq (.arg i) (.lit target), fun xs => by
        change (((Cmp.eq.evalWord xs[i] target).val != 0) = (xs[i] == target))
        simp [Cmp.evalWord, Cmp.test]
        split <;> simp_all [Fin.ext_iff]⟩⟩
  step
    | .set name e => do return Value.after (← assign ctx name e)
    | .bounded bound body => do
      (limit bound).bind fun n => do
        let pass ← PathControl.compileVisit (fun _ => .ok ()) (visitRules ctx) body
        return Value.after (pass.loop n)
    | _ => .error "expected a local assignment, bounded repeat, test or return in a pure word body"

def lower (params : List String) (locals : List (String × Expr)) (stmts : List ArrayStmt) :
    Except String (Value params.length) := do
  let ctx ← locals.foldlM (fun c (name, e) => push c name e)
    (⟨params, .identity _⟩ : Context params)
  let body ← (rules ctx).compile (.error "word function can fall through without returning a value") stmts
  return Value.after ctx.init body

end V.WordCore
