import Lean.Data.Json
import V.Parser
import V.ArrayChecker

namespace Feedback
open V

theorem formula_add (resolve : String → Except String (α → Word)) (e : Expr) (w : Word) :
    Borrow.formula resolve (.bin .add e (.lit w.val)) =
    (Borrow.formula resolve e).map (fun v =>
      ⟨fun env => Bin.add.evalWord (v.read env) w, v.cost + 2⟩) := by
  unfold Borrow.formula
  rw [Expr.scalar]
  · generalize Expr.scalar _ e = y
    have lit : Borrow.wordLiteral w.val = .ok w := by
      simp [Borrow.wordLiteral, Word.ofNat?, w.isLt]
    generalize h : Expr.scalar _ (.lit w.val) = z
    change (do
      let c ← Borrow.wordLiteral w.val
      pure (fun _ : α => c)) = z at h
    rw [lit] at h
    subst z
    cases y <;> rfl
  · simp

/-- A single SSA chain. Each add reads the preceding result, starting with %x. -/
inductive Chain where
  | arg
  | add (prev : Chain) (k : Word)

def Chain.expr (arg : String) : Chain → Expr
  | .arg => .var arg
  | .add prev k => .bin .add (prev.expr arg) (.lit k.val)

/-- Reification recovers the exact source AST, including the order of additions. -/
structure Annotated (arg : String) (e : Expr) where
  erase : Chain
  origin : erase.expr arg = e

def lower (arg : String) : (e : Expr) → Except String (Annotated arg e)
  | .var name => do
    if h : arg = name then return ⟨.arg, by rw [← h]; rfl⟩
    throw "unknown word"
  | .bin .add e (.lit k) => do
    let ⟨prev, h⟩ ← lower arg e
    if fits : k < radix then
      return ⟨.add prev ⟨k, fits⟩, by simp [Chain.expr, h]⟩
    throw "literal exceeds i32"
  | _ => .error "expected the word parameter followed by literal additions"

def Chain.offset : Chain → Nat
  | .arg => 0
  | .add prev k => (prev.offset + k.val) % radix

def read {α : Type} (resolve : String → Except String (α → Word)) (e : Expr) :=
  (Borrow.formula resolve e).map Borrow.Formula.read

theorem read_chain {α : Type} (resolve : String → Except String (α → Word)) (arg : String) (c : Chain) :
    read resolve (c.expr arg) = (resolve arg).map fun r env =>
      ⟨((r env).val + c.offset) % radix, Nat.mod_lt _ (by decide)⟩ := by
  induction c with
  | arg =>
    unfold read Borrow.formula
    rw [Chain.expr, Expr.scalar]
    generalize h : (ScalarContext.variableRef _ arg) = r
    change resolve arg = r at h
    rw [h]
    cases r with
    | error => rfl
    | ok r =>
      simp [Except.map, Chain.offset, Nat.mod_eq_of_lt (r _).isLt]
      rfl
  | add prev k ih =>
    have step : read resolve ((prev.add k).expr arg) =
        (read resolve (prev.expr arg)).map (fun r env => Bin.add.evalWord (r env) k) := by
      unfold read
      rw [Chain.expr, formula_add]
      cases Borrow.formula resolve (prev.expr arg) <;> rfl
    rw [step, ih]
    cases resolve arg with
    | error => rfl
    | ok r =>
      simp [Except.map, Chain.offset, Bin.evalWord, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

def validate (arg : String) (e : Expr) (source : Annotated arg e)
    (target : Chain) : Except String (PLift (∀ {α : Type} (resolve : String → Except String (α → Word)),
      read resolve e = read resolve (target.expr arg))) := do
  if h : source.erase.offset = target.offset then
    return ⟨by
      intro α resolve
      rw [← source.origin, read_chain, read_chain, h]⟩
  throw s!"semantic mismatch at input 0: {source.erase.offset} vs {target.offset}"

def Chain.constants : Chain → List Word
  | .arg => []
  | .add prev k => k :: prev.constants

/-- Source charges in the annotation include the final return tick. -/
theorem Annotated.steps (a : Annotated arg e) :
    1 + e.cost = 2 * a.erase.constants.length + 2 := by
  obtain ⟨chain, rfl⟩ := a
  change 1 + (chain.expr arg).cost = 2 * chain.constants.length + 2
  induction chain <;> simp [Chain.expr, Chain.constants, Expr.cost] <;> omega

def header := "source_filename = \"v\"\n\ndefine i32 @kernel(i32 %x) {\n"

/-- The same typed chain prints with or without source and cost annotations. -/
def emit (f : ArrayFn) (cap : Nat) (c : Chain) (evidence : Bool) : String := Id.run do
  let note := fun s : String => if evidence then " ; V " ++ s else ""
  let mut out := header
  if evidence then
    out := out ++ note s!"{f.name} line {f.source.line}, steps at_most {cap}, array untouched" ++ "\n"
  let mut operand := "%x"
  for k in c.constants.reverse, i in [0:c.constants.length] do
    let dest := s!"%t{i}"
    out := out ++ s!"  {dest} = add i32 {operand}, {k.val}" ++
      note s!"return add #{i}, +2 steps (literal and add)" ++ "\n"
    operand := dest
  return out ++ s!"  ret i32 {operand}" ++ note "+2 steps (argument and return)" ++ "\n}\n"

/-- Accept only a whole module in opt's exact printed subset. In particular,
    nsw/nuw, extra instructions, attributes and metadata cannot pass through. -/
def decode (ir : String) : Except String Chain := do
  let pre := "; ModuleID = '<stdin>'\n" ++ header
  unless ir.startsWith pre do throw "unexpected LLVM header"
  match (ir.dropPrefix pre).toString.splitOn "\n" with
  | ["  ret i32 %x", "}", ""] => return .arg
  | [line, ret, "}", ""] =>
    let [dest, value] := line.splitOn " = add i32 %x, "
      | throw "expected one unflagged i32 add"
    let some i := (dest.dropPrefix "  %t").toString.toNat?
      | throw "invalid SSA name"
    unless dest == s!"  %t{i}" && ret == s!"  ret i32 %t{i}" do
      throw "unexpected SSA definition or return"
    let some k := value.toInt? | throw "expected signed i32 literal"
    unless value == toString k && -2147483648 ≤ k && k < 2147483648 do
      throw "invalid signed i32 literal"
    return .add .arg (← Borrow.wordLiteral (k % (radix : Int)).toNat)
  | _ => throw "unexpected LLVM body"

def library (f : ArrayFn) (arg : String) (cap : Nat) (c : Chain) : String :=
  let expr := c.constants.reverse.foldl (fun s k => s ++ s!" + {k.val}") arg
  s!"fn {f.name}(mut array {f.array}, word {arg}) returns word steps at_most {cap} " ++
    "{\n  return " ++ expr ++ ";\n}\n"

def inferSteps (f : ArrayFn) : Except String Nat := do
  let .lit steps := (← Borrow.compile { f with budget := none }).bound
    | throw "expected a constant inferred price"
  return steps

/-- Keep the link back to the original declaration out of LLVM's trust
    boundary. The report is descriptive and is never read by the validator. -/
private def report (path : String) (f : ArrayFn) (cap : Nat)
    (original replacement : Chain) (before after : Nat) : Lean.Json :=
  let row := fun (c : Chain) (cost : Nat) => Lean.Json.mkObj [
    ("v_body_steps", Lean.toJson cost),
    ("wrapping_adds", Lean.toJson (c.constants.reverse.map Fin.val))]
  Lean.Json.mkObj [
    ("file", Lean.toJson path), ("line", Lean.toJson f.source.line),
    ("function", Lean.toJson f.name), ("symbol", Lean.toJson "kernel"),
    ("steps_at_most", Lean.toJson cap), ("array_untouched", Lean.toJson true),
    ("source", row original before), ("optimized", row replacement after)]

def run (path : String) (out : System.FilePath) (candidate : Option String) : IO Unit := do
  let ⟨[], none, [], [], [f], []⟩ ← IO.ofExcept (parseModuleSource (← IO.FS.readFile path))
    | throw (IO.userError "expected a single function without imports or exports")
  let [arg] := f.params | throw (IO.userError "expected one word argument")
  let some (.lit cap) := f.budget | throw (IO.userError "expected a constant steps at_most")
  let [.ret (some e)] := f.body | throw (IO.userError "expected a single return")
  unless f.inputs.isEmpty && f.locals.isEmpty && f.contract.isNone && f.returnsWord do
    throw (IO.userError "expected a simple word function")
  let direct ← IO.ofExcept (inferSteps f)
  let source ← IO.ofExcept (lower arg e)
  let verdict := match Borrow.compile f with
    | .ok _ => "accepted"
    | .error msg => s!"rejected ({msg})"
  IO.println s!"{path}:{f.source.line} {f.name}: {direct} V steps, {verdict}"
  IO.FS.createDir out
  IO.FS.writeFile (out / "annotated.ll") (emit f cap source.erase true)
  let raw := emit f cap source.erase false
  IO.FS.writeFile (out / "source.ll") raw
  let ir ← match candidate with
    | some file => IO.FS.readFile file
    | none => do
      let result ← IO.Process.output { cmd := "opt-21", args := #["-S", "-passes=instcombine", "-"] } raw
      unless result.exitCode == 0 do throw (IO.userError result.stderr)
      pure result.stdout
  let target ← IO.ofExcept (decode ir)
  let _ ← IO.ofExcept (validate arg e source target)
  let proposed := { f with body := [.ret (some (target.expr arg))] }
  let price ← IO.ofExcept (inferSteps proposed)
  IO.println s!"LLVM adds {source.erase.constants.length} -> {target.constants.length}, equivalent for every word"
  let _ ← IO.ofExcept (Borrow.compile proposed)
  IO.FS.writeFile (out / "optimized.ll") ir
  IO.FS.writeFile (out / "optimized.vlib") (library f arg cap target)
  IO.FS.writeFile (out / "feedback.json") (report path f cap source.erase target direct price).pretty
  IO.println s!"replacement accepted: {price} V steps <= {cap}"

end Feedback

def main (args : List String) : IO Unit := do
  match args with
  | [src, out] => Feedback.run src out none
  | [src, out, candidate] => Feedback.run src out (some candidate)
  | _ => throw (IO.userError "expected SOURCE.vlib NEW_DIRECTORY [CANDIDATE.ll]")
