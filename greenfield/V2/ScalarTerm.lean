import V2.ScalarExpr

/-! A successful symbolic evaluation produces a term together with a proof.
The evaluation budget only affects whether a proof can be found. -/
namespace V2.Scalar

abbrev Check := StateT Nat Option

def visit : Check Unit := do
  let n+1 ← get | failure
  set n

def Term.nodes : Term α → Nat
  | .lit _ | .var _ => 1
  | .unary _ x => x.nodes + 1
  | .bin _ x y => x.nodes + y.nodes + 1
  | .select c x y => c.nodes + x.nodes + y.nodes + 1

def Term.check (t : Term α) : Check Unit := do
  let n ← get
  let size := t.nodes
  guard (size ≤ 1024 && size ≤ n)
  set (n - size)

private def termAt (terms : List (Term String)) (i : Nat) : Term String :=
  terms[i]?.getD (.lit 0)

private theorem terms_eval (ts : List (Term String)) (env : Env) :
    values (ts.map (Term.eval env)) = fun i => (termAt ts i).eval env := by
  funext i
  simp only [values, termAt, List.getElem?_map]
  cases ts[i]? <;> rfl

mutual
def Expr.symbol (e : Expr) : Check { t : Term String // ∀ env, e.eval env = t.eval env } :=
  match e with
  | .lit x => pure ⟨.lit x, fun _ => rfl⟩
  | .var name => pure ⟨.var name, fun _ => rfl⟩
  | .unary op e => do
    visit
    let ⟨t,ok⟩ ← e.symbol
    return ⟨.unary op t, fun env => congrArg op.eval (ok env)⟩
  | .bin op a b => do
    visit
    let ⟨x,hx⟩ ← a.symbol
    let ⟨y,hy⟩ ← b.symbol
    return ⟨.bin op x y, fun env => congr (congrArg op.eval (hx env)) (hy env)⟩
  | .select c a b => do
    visit
    let ⟨t,ht⟩ ← c.symbol
    let ⟨x,hx⟩ ← a.symbol
    let ⟨y,hy⟩ ← b.symbol
    return ⟨.select t x y, by
      intro env
      change (if c.eval env != 0 then a.eval env else b.eval env) = _
      rw [ht, hx, hy]
      rfl⟩
  | .call h args => match eq : h.result with
  | none => failure
  | some body => do
    visit
    let ⟨ts,ok⟩ ← args.symbol
    (body.subst (termAt ts)).check
    return ⟨body.subst (termAt ts), by
      intro env
      change (h.run (args.run env).1).1 = _
      rw [h.correct _ body eq, ok, terms_eval, Term.subst_eval]⟩

def Args.symbol (args : Args) :
    Check { ts : List (Term String) // ∀ env, (args.run env).1 = ts.map (Term.eval env) } :=
  match args with
  | .nil => pure ⟨[], fun _ => rfl⟩
  | .cons x xs => do
    visit
    let ⟨t,h⟩ ← x.symbol
    let ⟨ts,ok⟩ ← xs.symbol
    return ⟨t :: ts, fun env => congr (congrArg List.cons (h env)) (ok env)⟩
end

end V2.Scalar
