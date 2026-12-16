import V.WordLowering
import V.WordLink

namespace V.WordSource
open WordCore Core

/-- Resolve direct calls in the same lexical environment as the linker.
    The body evaluator gets neither the lowering nor its certificate. -/
def runFunction (env : WordEnv) (fn : WordFn) : Body fn.params := fun xs => do
  let locals ← (fn.locals.mapM fun ((name, e) : String × Expr) => do return (name, ← env.resolve e)).toOption
  let stmts ← (fn.body.mapM (ArrayStmt.mapExpressions env.resolve)).toOption
  program stmts fn.params locals xs

/-- A successful link proves totality, data and actual work for every
    input to the source declaration. Calls use the earlier functions'
    published interpreters. No syntactic restriction on branches or
    nesting is assumed beyond the checks in the linker. -/
theorem compile_adequate {env : WordEnv} {fn : WordFn} {cert : WordEnv.Certified fn}
    (ok : env.compile fn = .ok cert) :
    ∃ arity : cert.val.params.length = fn.params.length, ∀ xs,
      runFunction env fn (xs.cast arity) = some (cert.val.interpret xs) := by
  dsimp only [WordEnv.compile] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  case isFalse => contradiction
  simp only [bind_ok] at ok
  obtain ⟨locals, hl, stmts, hs, ok⟩ := ok
  split at ok
  · contradiction
  rename_i v hv
  split at ok
  · contradiction
  obtain ⟨⟨_⟩, _, ok⟩ := bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  have agree (xs : Frame fn.params) : runFunction env fn xs = some (v.code.program.eval xs) := by
    dsimp only [runFunction]
    erw [hl, hs]
    rw [← v.code.agrees]
    exact lower_adequate hv xs
  split at ok
  · cases ok; exact ⟨rfl, agree⟩
  · split at ok
    · cases ok; exact ⟨rfl, agree⟩
    · contradiction

/-- Read the guarantees entirely in terms of the function declaration
    and its direct source evaluation. -/
theorem guarantees {env : WordEnv} {fn : WordFn} {cert : WordEnv.Certified fn}
    (ok : env.compile fn = .ok cert) (xs : Frame fn.params) :
    ∃ w ticks, runFunction env fn xs = some (w, ticks) ∧
      (∀ n, fn.budget = some n → ticks ≤ n) ∧
      (∀ n, fn.resultCap = some n → w.val ≤ n) ∧
      (∀ t, WordContract.declared fn = .ok (some t) → w = t.eval xs) := by
  obtain ⟨arity, run⟩ := compile_adequate ok
  let args := xs.cast arity.symm
  have back : args.cast arity = xs := Vector.ext fun i hi => rfl
  have eq := run args
  rw [back] at eq
  have bounds := WordEnv.guarantees fn cert args
  refine ⟨_, _, eq, bounds.2, bounds.1, fun t decl => ?_⟩
  obtain ⟨_, exactValue⟩ := WordEnv.exact_result fn cert t decl
  exact (exactValue args).trans (congrArg t.eval back)

end V.WordSource
