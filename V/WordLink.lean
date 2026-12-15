import V.ArrayFrame
import V.MapExpressions

namespace V

/-- The module ordinal distinguishes a diamond import from two declarations
    with the same spelling. A closed evaluator retains no external names. -/
abbrev WordEnv := Std.HashMap String (Nat × WordCode)

namespace WordEnv

def resolve (env : WordEnv) : Expr → Except String Expr
  | .invoke name args _ => do
    let some (_, code) := env[name]?
      | throw s!"unknown word function '{name}' (calls require an earlier declaration)"
    unless args.length == code.params.length do
      throw s!"wrong number of arguments for word function '{name}': expected {code.params.length}, got {args.length}"
    for arg in args do
      if let .lit n := arg then
        unless n < radix do throw s!"word operand {n} exceeds 4294967295"
    return .invoke name (← args.mapM (resolve env)) (some code)
  | .bin op x y => return .bin op (← resolve env x) (← resolve env y)
  | .compare op x y => return .compare op (← resolve env x) (← resolve env y)
  | .min x y => return .min (← resolve env x) (← resolve env y)
  | .select test x y => return .select (← resolve env test) (← resolve env x) (← resolve env y)
  | e@(.lit ..) | e@(.var ..) | e@(.length ..) => return e

/-- A pure block always returns a word. A branch reserves the larger
    arm but executes and charges only the selected one. -/
private structure Block (ρ : Type) where
  cost : Nat
  run : ρ → Timed Word cost
  variableCost : Bool

private def branch {n : Nat} (test : ρ → Timed Bool n) (yes no : Block ρ) : Block ρ where
  cost := n + max yes.cost no.cost
  variableCost := true
  run env := (test env).bind fun take =>
    if take then
      let r := yes.run env
      ⟨r.val, r.spent, Nat.le_trans r.paid (Nat.le_max_left ..)⟩
    else
      let r := no.run env
      ⟨r.val, r.spent, Nat.le_trans r.paid (Nat.le_max_right ..)⟩

private def rules (names : List String) :
    Borrow.ControlRules (Block (Vector Word names.length)) where
  exit e := do
    let some value := e | throw "expected a word after 'return'"
    let run ← Borrow.timedFormula (Borrow.frameWord names) value
    return ⟨value.cost + 1, fun xs => (run xs).add 1, value.variableCost⟩
  test expr := do
    let run ← Borrow.timedFormula (Borrow.frameWord names) expr
    return branch (n := expr.cost + 1) fun xs =>
      ((run xs).map fun w => w.val != 0).add 1
  immediate name n := do
    let read ← Borrow.frameWord names name
    let target ← Borrow.wordLiteral n
    return branch (n := 1) fun xs => .full (read xs == target) 1
  step _ := throw "pure word bodies allow only tests and returns after local declarations"

/-- Word functions have no owner, array or count environment. Calls share
    this closed formula and keep argument evaluation in the caller. -/
def compile (env : WordEnv) (fn : WordFn) :
    Except String { code : WordCode // ∀ cap, fn.budget = some cap → ∀ args,
      (Expr.invoke fn.name args (some code)).cost ≤ Expr.argsCost args + cap } := do
  if ["min", "select", "len"].contains fn.name then
    throw s!"'{fn.name}' is a built-in word operation"
  if env.contains fn.name then throw s!"duplicate word function '{fn.name}'"
  unless fn.params.Nodup do throw "word parameter names must be distinct"
  let locals ← fn.locals.mapM fun (name, e) => return (name, ← env.resolve e)
  let init ← Borrow.prepareWords fn.params locals
  let stmts ← fn.body.mapM (ArrayStmt.mapExpressions env.resolve)
  let body ← (rules init.names).compile (.error "word function can fall through without returning a value") stmts
  let steps := init.frame.cost + body.cost
  let code : WordCode := ⟨fn.params, steps, fun args => (init.frame.timed args).bind body.run,
    body.variableCost || locals.any (·.2.variableCost)⟩
  match h : fn.budget with
  | none => return ⟨code, by simp [h]⟩
  | some cap =>
    if fits : steps ≤ cap then
      return ⟨code, by
        intro limit eq args
        rw [h] at eq
        obtain rfl := Option.some.inj eq
        exact Nat.add_le_add_left fits (Expr.argsCost args)⟩
    else throw s!"cannot prove {steps} ≤ {cap} (including return)"

def extend (imports : WordEnv) (ordinal : Nat) (decls : List WordFn) : Except String WordEnv := do
  let mut env := imports
  for fn in decls do
    let code ← (env.compile fn).mapError fun msg => fn.source.addContext s!"in {fn.name}: {msg}"
    env := env.insert fn.name (ordinal, code.val)
  return env

def bindArray (env : WordEnv) (fn : ArrayFn) : Except String ArrayFn :=
  (fn.mapExpressions env.resolve).mapError fun msg => fn.source.addContext s!"in {fn.name}: {msg}"

def bindOwner (env : WordEnv) (fn : OwnFn) : Except String OwnFn :=
  (fn.mapExpressions env.resolve).mapError fun msg => fn.source.addContext s!"in {fn.name}: {msg}"

def prices (env : WordEnv) : List (String × WordCode) :=
  (env.toList.map fun (name, _, code) => (name, code)).mergeSort (·.1 ≤ ·.1)

/-- Resolve calls before preflight, including in skipped continuations. -/
def bindPool (imports : WordEnv) (p : Pool) : Except String Pool := do
  let env ← imports.extend 0 p.words
  for name in p.functions.map ArrayFn.name ++ p.owners.map OwnFn.name do
    if env.contains name then throw s!"duplicate function '{name}'"
  let functions ← p.functions.mapM env.bindArray
  let owners ← p.owners.mapM env.bindOwner
  let body ← p.body.zipIdx.mapM fun (op, i) =>
    (op.mapExpressions env.resolve).mapError fun render => render (p.sites[i]?.getD default)
  return { p with functions, owners, body, words := [], wordPrices := env.prices }

end WordEnv
end V
