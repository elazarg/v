import V.WordProgram
import V.WordLink

namespace V.WordSource

open WordCore Core
variable {params : List String} (ctx : Context params)

private theorem explicitBind {x : Except String α} {f : α → Except String β} {y : β} :
    x.bind f = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [Except.bind]

private theorem expr {ns : List String} {e : Expr} {v : Value ns.length}
    (ok : expression ns e = .ok v) (xs : Frame ns) :
    eval ns xs e = some (v.code.program.eval xs) := by
  rw [← v.code.agrees]
  exact (adequate ns ok).2 xs

private theorem condition_ok {e : Expr} {t : Symbolic.Test ctx.names.length}
    (ok : condition ctx.names e = .ok t) : Models (truth ctx.names e) t.code.program.eval := by
  simp only [condition, bind_ok, pure, Except.pure] at ok
  obtain ⟨v, hv, ok⟩ := ok
  split at ok <;> rename_i h <;> cases ok <;> intro xs <;>
    rw [truth, expr hv, ← v.code.agrees] <;>
    simp only [bind, Option.bind, pure]
  all_goals rw [← Core.Code.agrees]; split <;> first | rfl | simp [direct] at h

private theorem store_ok {name : String} {e : Expr} {a}
    (ok : assign ctx name e = .ok a) : Models (store ctx.names name e) a.code.program.eval := by
  unfold assign at ok
  obtain ⟨i, hi, ok⟩ := explicitBind.mp ok
  split at ok
  · contradiction
  simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨v, hv, rfl⟩ := ok
  unfold Borrow.wordSlot at hi
  dsimp only at hi
  split at hi
  · rename_i lt
    cases hi
    intro xs
    simp only [store, expr hv, bind, Option.bind, dite_eq_left lt]
    change some (_, _) = some (Model.seq _ _ xs)
    simp only [Model.seq, Code.fork, Code.pure, Model.fork, Program.eval, Nat.zero_add]
    rfl
  · contradiction

private abbrev VisitCode (ctx : Context params) (tail : Except String (WordCore.Visit ctx))
    (path : RepeatStmt) :=
  PathControl.compilePath (fun _ => .ok ()) (visitRules ctx) [] tail path

private def Visits (tail : Except String (WordCore.Visit ctx)) (src : Pass ctx.names) : Prop :=
  ∀ v, tail = .ok v → Models src v.code.program.eval

private theorem finish : Visits ctx (.ok (.exit true)) (leave ctx.names true) := by
  intro v h
  cases h
  exact fun _ => rfl

private theorem visit_ok (path : RepeatStmt) {tail src} (next : Visits ctx tail src) :
    Visits ctx (VisitCode ctx tail path) (visit ctx.names src path) := by
  induction path generalizing tail src with
  | done => exact next
  | stop | next =>
    intro v h
    cases h
    exact fun _ => rfl
  | probe =>
    intro v h
    simp only [VisitCode, PathControl.compilePath, visitRules, explicitBind] at h
    simp [bind, Except.bind] at h
  | step op rest ih =>
    intro v h
    simp only [VisitCode, PathControl.compilePath, bind_ok] at h
    obtain ⟨pre, hp, t, ht, hv⟩ := h
    cases op <;> try contradiction
    simp only [visitRules, bind_ok, pure, Except.pure, Except.ok.injEq] at hp
    obtain ⟨edit, he, rfl⟩ := hp
    cases hv
    exact (store_ok ctx he).seq (ih next t ht)
  | branch e yes no rest l r ih =>
    intro v h
    simp only [VisitCode, PathControl.compilePath, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨choose, hc, a, ha, b, hb, rfl⟩ := h
    simp only [visitRules, bind_ok, pure, Except.pure, Except.ok.injEq] at hc
    obtain ⟨t, ht, rfl⟩ := hc
    exact (condition_ok ctx ht).branch (l (ih next) a ha) (r (ih next) b hb)
  | nested bound inner rest l ih =>
    intro v h
    cases bound
    case counted => simp [VisitCode, PathControl.compilePath, visitRules, bind, Except.bind] at h
    all_goals
      simp only [VisitCode, PathControl.compilePath, bind_ok] at h
      obtain ⟨a, ha, b, hb, hv⟩ := h
      try contradiction
    cases hv
    exact ((l (finish ctx) a ha).loop _).seq (ih next b hb)

private theorem exit_ok {e v} (ok : (rules ctx).exit e = .ok v) :
    Models (returnWord ctx.names e) v.code.program.eval := by
  cases e <;> try contradiction
  simp only [rules, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨t, ht, rfl⟩ := ok
  intro xs
  simp only [returnWord, bind, Option.bind, expr ht]
  rfl

private theorem equal_ok {name n chooseFn} (ok : (rules ctx).immediate name n = .ok chooseFn)
    {x y : Body ctx.names} {u v : Value ctx.names.length}
    (left : Models x u.code.program.eval) (right : Models y v.code.program.eval) :
    Models (choose (immediate ctx.names name n) x y) (chooseFn u v).code.program.eval := by
  simp only [rules, explicitBind] at ok
  obtain ⟨i, hi, ok⟩ := ok
  unfold Borrow.wordSlot at hi
  dsimp only at hi
  split at hi
  · rename_i lt
    cases hi
    unfold Borrow.wordLiteral at ok
    cases h : Word.ofNat? n <;> rw [h] at ok
    · contradiction
    · rename_i w
      cases ok
      refine Models.branch (t := fun xs => (xs[ctx.names.idxOf name]'lt == w, 1)) ?_ left right
      intro xs
      unfold Word.ofNat? at h
      split at h
      · cases h
        change Vector Word ctx.names.length at xs
        simp only [immediate, getElem?_pos xs (ctx.names.idxOf name) lt]
        rfl
      · contradiction
  · contradiction

private def Returns (tail : Except String (Value ctx.names.length)) (src : Body ctx.names) : Prop :=
  ∀ v, tail = .ok v → Models src v.code.program.eval

private theorem block_ok (stmts : List ArrayStmt) {tail src} (next : Returns ctx tail src) :
    Returns ctx ((rules ctx).compile tail stmts) (block ctx.names src stmts) := by
  cases stmts with
  | nil => rw [block]; exact next
  | cons s rest =>
    have ih := block_ok rest next
    intro v h
    rw [Borrow.ControlRules.compile] at h
    cases s <;> rw [Borrow.ControlRules.statement] at h
    case ret =>
      dsimp only at h
      split at h
      · rw [block]; exact exit_ok ctx h
      · contradiction
    case guardEq =>
      simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := h
      rw [block]
      exact equal_ok ctx hc (exit_ok ctx ha) (ih b hb)
    case branch test yes no =>
      simp only [explicitBind, bind_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨_, _, c, hc, a, ha, b, hb, rfl⟩ := h
      simp only [rules, bind_ok, pure, Except.pure, Except.ok.injEq] at hc
      obtain ⟨t, ht, rfl⟩ := hc
      rw [block]
      exact (condition_ok ctx ht).branch (block_ok yes ih a ha) (block_ok no ih b hb)
    all_goals try solve | intros; contradiction
    all_goals
      simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨c, hc, a, ha, rfl⟩ := h
      try contradiction
    case set =>
      simp only [rules, bind_ok, pure, Except.pure, Except.ok.injEq] at hc
      obtain ⟨edit, he, rfl⟩ := hc
      rw [block]
      exact (store_ok ctx he).seq (ih a ha)
    case bounded bound body =>
      simp only [rules, explicitBind, bind_ok, pure, Except.pure, Except.ok.injEq,
        PathControl.compileVisit] at hc
      obtain ⟨n, hn, pass, ⟨_, _, hp⟩, rfl⟩ := hc
      cases bound <;> try contradiction
      cases hn
      rw [block]
      exact ((visit_ok ctx body (finish ctx) pass hp).loop _).seq (ih a ha)
termination_by sizeOf stmts
decreasing_by all_goals simp_wf; omega


private def withLocals (ctx : Context params) (stmts : List ArrayStmt)
    (locals : List (String × Expr)) : Body params :=
  followed (fun xs => some (ctx.init.code.program.eval xs)) (program stmts ctx.names locals)

private theorem push_ok (stmts : List ArrayStmt) (rest : List (String × Expr)) (name : String)
    (e : Expr) {next : Context params} (ok : push ctx name e = .ok next) :
    withLocals ctx stmts ((name, e) :: rest) = withLocals next stmts rest := by
  unfold push at ok
  split at ok
  · contradiction
  simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨v, hv, rfl⟩ := ok
  funext xs
  simp only [withLocals, followed, program, localValue, bind, Option.bind, expr hv,
    Symbolic.Change.seq, Code.seq, Code.pure, Code.fork, Program.eval, Model.seq, Model.fork,
    Nat.zero_add, pure]
  generalize result : program stmts (ctx.names ++ [name]) rest _ = t
  erw [result]
  cases t <;> simp [Nat.add_assoc]

private theorem locals_ok (stmts : List ArrayStmt) (locals : List (String × Expr))
    {last : Context params} (ok : locals.foldlM (fun c (name, e) => push c name e) ctx = .ok last) :
    withLocals ctx stmts locals = withLocals last stmts [] := by
  induction locals generalizing ctx with
  | nil => cases ok; rfl
  | cons head rest ih =>
    obtain ⟨name, e⟩ := head
    rw [List.foldlM_cons] at ok
    obtain ⟨next, hn, tail⟩ := bind_ok.mp ok
    exact (push_ok ctx stmts rest name e hn).trans (ih next tail)

/-- The independent statement interpreter agrees with the executable
    for every successfully lowered function, on every argument vector. -/
theorem lower_adequate {locals : List (String × Expr)} {stmts : List ArrayStmt}
    {v : Value params.length} (ok : lower params locals stmts = .ok v) (xs : Frame params) :
    program stmts params locals xs = some ((v.code.run xs).val, (v.code.run xs).spent) := by
  rw [v.code.agrees]
  simp only [lower, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨last, hl, body, hb, rfl⟩ := ok
  have init := locals_ok ⟨params, .identity _⟩ stmts locals hl
  have start : withLocals ⟨params, .identity _⟩ stmts locals xs = program stmts params locals xs := by
    simp only [withLocals, followed, Symbolic.Change.identity, Code.pure, Program.eval,
      bind, Option.bind]
    cases eq : program stmts params locals xs <;> erw [eq] <;> simp
  rw [← start, init]
  exact Models.seq (fun _ => rfl) (block_ok last stmts (fun _ h => by contradiction) body hb) xs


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
  simp only [bind_ok, explicitBind] at ok
  obtain ⟨locals, hl, stmts, hs, v, hv, ok⟩ := ok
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
