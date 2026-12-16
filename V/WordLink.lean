import V.Diagnostics
import V.ArrayFrame
import V.WordContract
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

abbrev Certified (fn : WordFn) :=
  { code : WordCode // code.resultCap = fn.resultCap ∧
      (∀ cap, fn.budget = some cap → ∀ args,
        (Expr.invoke fn.name args (some code)).cost ≤ Expr.argsCost args + cap) ∧
      ∃ h : code.params.length = fn.params.length,
        WordContract.declared fn = .ok (cast (congrArg (fun n => Option (WordTerm n)) h) code.resultEq) }

/-- Word functions have no owner, array or count environment. Calls share
    this closed formula and keep argument evaluation in the caller. -/
def compile (env : WordEnv) (fn : WordFn) : Except String (Certified fn) := do
  if ["min", "select", "len"].contains fn.name then
    throw s!"'{fn.name}' is a built-in word operation"
  if env.contains fn.name then throw s!"duplicate word function '{fn.name}'"
  unless fn.params.Nodup do throw "word parameter names must be distinct"
  let locals ← fn.locals.mapM fun (name, e) => return (name, ← env.resolve e)
  let stmts ← fn.body.mapM (ArrayStmt.mapExpressions env.resolve)
  match lowered : WordCore.lower fn.params locals stmts with
  | .error msg => throw msg
  | .ok body => do
    match declared : WordContract.declared fn with
    | .error msg => throw msg
    | .ok post =>
      let ⟨correct⟩ ← WordContract.check fn.params body
        (WordSource.Forward.explain fn.params locals stmts body lowered) post
      if h : body.upper ≤ fn.resultCap.getD (radix - 1) then
        let steps := body.code.cost
        let code : WordCode := {
          params := fn.params, cost := steps, run := body.code.run
          variableCost := body.code.varies, resultCap := fn.resultCap, resultEq := post, correct
          within xs := Nat.le_trans (body.valid xs) h
          interpret := body.code.program.eval, adequate := body.code.agrees }
        match h : fn.budget with
        | none => return ⟨code, ⟨rfl, by simp [h], rfl, declared⟩⟩
        | some cap =>
          if fits : steps ≤ cap then
            return ⟨code, by
              refine ⟨rfl, ?_, rfl, declared⟩
              intro limit eq args
              rw [h] at eq
              obtain rfl := Option.some.inj eq
              exact Nat.add_le_add_left fits (Expr.argsCost args)⟩
          else throw s!"cannot prove {steps} ≤ {cap} (including return)"
      else throw s!"cannot prove result <= {fn.resultCap.getD (radix - 1)} (inferred upper bound {body.upper})"

private theorem read_cast {j k : Nat} (h : j = k) (post : Option (WordTerm j))
    (t : WordTerm k) (eq : cast (congrArg (fun n => Option (WordTerm n)) h) post = some t)
    (xs : Vector Word j) : ∃ u, post = some u ∧ u.eval xs = t.eval (xs.cast h) := by
  subst k
  exact ⟨t, eq, rfl⟩

/-- Relate the formula resolved in the source parameter scope directly
    to the reference interpreter, including calls into other providers. -/
theorem exact_result (fn : WordFn) (checked : Certified fn)
    (t : WordTerm fn.params.length) (decl : WordContract.declared fn = .ok (some t)) :
    ∃ h : checked.val.params.length = fn.params.length, ∀ xs,
      (checked.val.interpret xs).1 = t.eval (xs.cast h) := by
  obtain ⟨h, eq⟩ := checked.property.2.2
  refine ⟨h, fun xs => ?_⟩
  obtain ⟨u, hu, value⟩ := read_cast h checked.val.resultEq t (Except.ok.inj (eq.symm.trans decl)) xs
  rw [← checked.val.adequate]
  exact (checked.val.correct u hu xs).trans value

/-- Read both public guarantees directly on the reference evaluator.
    Neither conclusion needs a fixed input or a successful test run. -/
theorem guarantees (fn : WordFn) (checked : Certified fn)
    (xs : Vector Word checked.val.params.length) :
    let out := checked.val.interpret xs
    (∀ n, fn.resultCap = some n → out.1.val ≤ n) ∧
    (∀ n, fn.budget = some n → out.2 ≤ n) := by
  rw [← checked.val.adequate]
  constructor
  · intro n published
    have valid := checked.val.within xs
    rw [checked.property.1.trans published] at valid
    exact valid
  · intro n budget
    have bound := checked.property.2.1 n budget []
    simp [Expr.cost, Expr.argsCost] at bound
    exact Nat.le_trans (checked.val.run xs).paid bound

private def depends (bad : List String) : Expr → Bool
  | .invoke name args _ => bad.contains name || args.any (depends bad)
  | .select test a b => depends bad test || depends bad a || depends bad b
  | .bin _ a b | .compare _ a b | .min a b => depends bad a || depends bad b
  | .lit _ | .var _ | .length _ => false

private def blocked (fn : WordFn) (bad : List String) : Bool :=
  let check := fun (e : Expr) => if depends bad e then Except.error "blocked" else .ok e
  fn.locals.any (fun (_, e) => depends bad e) ||
    fn.body.any (fun stmt => (stmt.mapExpressions check).toOption.isNone)

def extend (imports : WordEnv) (ordinal : Nat) (decls : List WordFn)
    (onFailure : WordEnv → List String := fun _ => []) : Except String WordEnv := do
  checkDeclarations imports decls WordFn.name blocked (onFailure := fun env _ => onFailure env) fun env fn => do
    let code ← (env.compile fn).mapError fun msg => fn.source.addContext s!"in {fn.name}: {msg}"
    return env.insert fn.name (ordinal, code.val)

def bindArray (env : WordEnv) (fn : ArrayFn) : Except String ArrayFn :=
  (fn.mapExpressions env.resolve).mapError fun msg => fn.source.addContext s!"in {fn.name}: {msg}"

def bindOwner (env : WordEnv) (fn : OwnFn) : Except String OwnFn :=
  (fn.mapExpressions env.resolve).mapError fun msg => fn.source.addContext s!"in {fn.name}: {msg}"

def prices (env : WordEnv) : List (String × WordCode) :=
  (env.toList.map fun (name, _, code) => (name, code)).mergeSort (·.1 ≤ ·.1)

/-- Resolve calls before preflight, including in skipped continuations. -/
def bindPool (imports : WordEnv) (p : Pool) (imported : String → Option Nat := fun _ => none)
    (onFailure : WordEnv → List String := fun _ => []) : Except String Pool := do
  let env ← imports.extend 0 p.words onFailure
  for name in p.functions.map ArrayFn.name ++ p.owners.map OwnFn.name do
    if env.contains name then throw s!"duplicate function '{name}'"
  let functions ← p.functions.mapM env.bindArray
  let owners ← p.owners.mapM env.bindOwner
  let arities := Std.HashMap.ofList (functions.map fun fn => (fn.name, fn.inputs.length))
  let readers := fun name => arities[name]? <|> imported name
  let body ← p.body.zipIdx.mapM fun (op, i) =>
    (op.mapExpressions env.resolve readers).mapError fun render => render (p.sites[i]?.getD default)
  return { p with functions, owners, body, words := [], wordPrices := env.prices }

end WordEnv
end V
