import V.Core
import V.PathControl
import V.ArrayControl

namespace V.WordCore

open Core Borrow

/-- A range certificate concerns the returned word, independently of time.
    Unknown expressions still have the word machine's universal bound. -/
structure Value (ρ : Type) where
  code : Code ρ Word
  upper : Nat
  valid : ∀ x, (code.run x).val.val ≤ upper

namespace Value

def any (c : Code ρ Word) : Value ρ :=
  ⟨c, radix - 1, fun x => Nat.le_sub_one_of_lt (c.run x).val.isLt⟩

def literal (n : Nat) : Except String (Value ρ) := do
  (wordLiteral n).map fun w => ⟨.pure (fun _ => w) 1, w.val, fun _ => Nat.le_refl _⟩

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

def binary (op : Bin) (a b : Value ρ) : Value ρ :=
  ⟨(a.code.fork b.code).seq (.pure (fun (x, y) => op.evalWord x y) 1),
    bound op a.upper b.upper, fun x =>
      bounded op (a.code.run x).val (b.code.run x).val (a.valid x) (b.valid x)⟩

def compare (op : Cmp) (a b : Value ρ) : Value ρ :=
  ⟨(a.code.fork b.code).seq (.pure (fun (x, y) => op.evalWord x y) 1),
    1, fun _ => op.evalWord_le ..⟩

def minimum (a b : Value ρ) : Value ρ :=
  ⟨(a.code.fork b.code).seq (.pure (fun (x, y) => min x y) 1),
    min a.upper b.upper, fun x => Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) (a.valid x),
      Nat.le_trans (Nat.min_le_right ..) (b.valid x)⟩⟩

/-- Unlike control flow, select evaluates both alternatives. -/
def select (test a b : Value ρ) : Value ρ :=
  ⟨((test.code.fork a.code).fork b.code).seq
      (.pure (fun ((t, x), y) => Word.select t x y) 1),
    max a.upper b.upper, fun x => by
      change (Word.select (test.code.run x).val (a.code.run x).val (b.code.run x).val).val ≤ _
      unfold Word.select
      split
      · exact Nat.le_trans (a.valid x) (Nat.le_max_left ..)
      · exact Nat.le_trans (b.valid x) (Nat.le_max_right ..)⟩

def branch (test : Code ρ Bool) (a b : Value ρ) : Value ρ :=
  ⟨.branch test a.code b.code, max a.upper b.upper, fun x => by
    simp only [Code.branch, Timed.bind]
    split
    · exact Nat.le_trans (a.valid x) (Nat.le_max_left ..)
    · exact Nat.le_trans (b.valid x) (Nat.le_max_right ..)⟩

def after (before : Code σ ρ) (v : Value ρ) : Value σ :=
  ⟨before.seq v.code, v.upper, fun x => v.valid (before.run x).val⟩

private def arguments (args : List (Value ρ)) :
    Code ρ { xs : List Word // xs.length = args.length } :=
  match args with
  | [] => .pure (fun _ => ⟨[], rfl⟩) 0
  | a :: rest =>
    (a.code.fork (arguments rest)).seq
      (.pure (fun (w, ws) => ⟨w :: ws.val, by simp [ws.property]⟩) 0)

/-- Arguments are evaluated once in the caller. Only the published cap
    crosses the call boundary, even when a private bound is tighter. -/
def invoke (f : WordCode) (args : Vector (Value ρ) f.params.length) : Value ρ :=
  let pack := (arguments args.toList).seq (Code.pure (fun xs =>
    (⟨xs.val.toArray, by simp [xs.property]⟩ : Vector Word f.params.length)) 0)
  let call : Code _ _ := ⟨f.cost, f.variableCost, f.run, .call f.interpret, f.adequate⟩
  after pack ⟨call, f.resultCap.getD (radix - 1), f.within⟩

end Value

abbrev Frame (names : List String) := Vector Word names.length

def expression (names : List String) (e : Expr) : Except String (Value (Frame names)) :=
  e.scalar (W := Value (Frame names)) {
    literal := Value.literal
    variableRef name := (frameWord names name).map fun read => .any (.pure read 1)
    length _ := throw "length requires a count expression"
    minimum := Value.minimum
    quotient x d := do return .binary .div x (← Value.literal d)
    asWord := .ok
    binary := Value.binary
    compare := Value.compare
    select := Value.select
    invoke := Value.invoke }

private def condition (names : List String) (e : Expr) : Except String (Code (Frame names) Bool) := do
  let v ← expression names e
  return v.code.seq (.pure (fun w => w.val != 0) 1)

structure Context (params : List String) where
  names : List String
  init : Code (Frame params) (Frame names)

private def push (ctx : Context params) (name : String) (e : Expr) : Except String (Context params) := do
  if params.contains (wordRoot name) || ctx.names.contains name then
    throw s!"local '{name}' shadows an existing binding"
  let v ← expression ctx.names e
  let add := (Code.pure id 0).fork v.code
  return ⟨ctx.names ++ [name],
    ctx.init.seq (add.seq (.pure (fun (xs, w) => (xs.push w).cast (by simp)) 1))⟩

private def assign (ctx : Context params) (name : String) (e : Expr) :
    Except String (Code (Frame ctx.names) (Frame ctx.names)) := do
  (wordSlot ctx.names name).bind fun i => do
    if params.contains name then throw s!"cannot assign read-only word parameter '{name}'"
    let v ← expression ctx.names e
    return ((Code.pure id 0).fork v.code).seq (.pure (fun (xs, w) => xs.set i.val w i.isLt) 1)

private def limit : RepeatBound → Except String Nat
  | .fixed n => .ok n
  | _ => .error "a word repeat requires a literal visit limit"

private abbrev Visit (ctx : Context params) := Code (Frame ctx.names) (Frame ctx.names × Bool)

/-- The same path compiler handles words, indexed visits, tree walks and
    amortized scans. A word-only frame has no address domains to bind. -/
private def visitRules (ctx : Context params) :
    PathControl.Lowering (D := Empty) (Expr × String) Unit (fun _ => Visit ctx) where
  finish := .ok (.pure (·, true) 1)
  stop := .pure (·, false) 1
  advance _ _ := .ok (.pure (·, true) 1)
  step _ op := do
    let .set name value := op | throw "array operations are unavailable in a pure word repeat"
    let edit ← assign ctx name value
    return fun tail => .ok (edit.seq tail)
  branch test := do return Code.branch (← condition ctx.names test)
  probe _ := .error "array operations are unavailable in a pure word repeat"
  weaken := id
  nest bound body rest := (limit bound).map fun n => (Code.loop n body).seq rest

private def rules (ctx : Context params) : ControlRules (Value (Frame ctx.names)) where
  exit e := do
    let some e := e | throw "expected a word after 'return'"
    let v ← expression ctx.names e
    return ⟨v.code.seq (.pure id 1), v.upper, v.valid⟩
  test e := do return Value.branch (← condition ctx.names e)
  immediate name n := do
    (frameWord ctx.names name).bind fun read =>
    (wordLiteral n).map fun target => Value.branch (.pure (fun xs => read xs == target) 1)
  step
    | .set name e => do return Value.after (← assign ctx name e)
    | .bounded bound body => do
      (limit bound).bind fun n => do
        let pass ← PathControl.compileVisit (fun _ => .ok ()) (visitRules ctx) body
        return Value.after (.loop n pass)
    | _ => .error "expected a local assignment, bounded repeat, test or return in a pure word body"

def lower (params : List String) (locals : List (String × Expr)) (stmts : List ArrayStmt) :
    Except String (Value (Frame params)) := do
  let ctx ← locals.foldlM (fun c (name, e) => push c name e)
    (⟨params, .pure id 0⟩ : Context params)
  let body ← (rules ctx).compile (.error "word function can fall through without returning a value") stmts
  return Value.after ctx.init body

end V.WordCore
