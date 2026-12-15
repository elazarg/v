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
  let body ← Borrow.formula (Borrow.frameWord init.names) (← env.resolve fn.body)
  let steps := init.frame.cost + body.cost + 1
  let code : WordCode := ⟨fn.params, steps, fun args => body.read (init.frame.run args)⟩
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
