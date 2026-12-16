import V2.ScalarLoop

namespace V2.Scalar.WordCode

/-- A symbolic edit pulls an expression on the final frame back to the entry.
This extra calculation is requested only for an exact result clause. -/
def Transform (p : Edit) : Type :=
  (t : Term String) → Check { u : Term String // ∀ (f : Frame) (s : Nat),
    f.signal = .normal → let out := (p.run sem f s).1
    out.signal = .normal ∧ t.eval out.env = u.eval f.env }

namespace Transform

def skip : Transform .skip := fun t => pure ⟨t, fun _ _ ok => ⟨ok, rfl⟩⟩

def write (dst : String) (e : Expr) : Transform (.prim (.write dst e)) := fun t => do
  visit
  let ⟨x,hx⟩ ← e.symbol
  let σ := fun k => if k = dst then x else Term.var k
  (t.subst σ).check
  return ⟨t.subst σ, by
    intro f s ok
    refine ⟨ok, ?_⟩
    rw [Term.subst_eval]
    apply congrArg (fun env => t.eval env)
    funext key
    change ({f with locals := f.locals.insert dst (e.eval f.env)} : Frame).env key = _
    by_cases eq : key = dst
    · simp [σ, eq, Frame.env, hx]
    · simp [σ, eq, Ne.symm eq, Frame.env, Term.eval, Std.HashMap.getElem?_insert]⟩

def seq {p q : Edit} (a : Transform p) (b : Transform q) : Transform (.seq p q) := fun t => do
  visit
  let ⟨mid, hq⟩ ← b t
  let ⟨out, hp⟩ ← a mid
  return ⟨out, by
    intro f s normal
    let r := p.run sem f s
    have first := hp f s normal
    have second := hq r.1 (r.2.cells.remaining s) first.1
    exact ⟨second.1, second.2.trans first.2⟩⟩

def gate {p : Edit} (a : Transform p) : Transform (guarded p) := fun t => do
  let ⟨out,ok⟩ ← a t
  return ⟨out, by
    intro f s normal
    simp only [guarded, Prog.run, sem, Prog.thenRun, choose, normal, beq_self_eq_true, ite_true,
      Sum.elim_inl]
    exact ok _ _ normal⟩

def step : Transform (.prim .step) := fun t =>
  pure ⟨t, by
    intro f s normal
    simp [Prog.run, sem, normal]⟩

def loop {p : Edit} (a : Transform p) : (n : Nat) → Transform (.loop n p)
  | 0 => fun t => pure ⟨t, fun _ _ ok => ⟨ok, rfl⟩⟩
  | n+1 => fun t => do
    visit
    let ⟨out,ok⟩ ← seq a (loop a n) t
    return ⟨out, ok⟩

def rep {p : Edit} (n : Nat) (a : Transform p) (eff : Flow p) : Transform (repeatEdit n p eff) := fun t => do
  guard (n ≤ 128)
  let ⟨out,ok⟩ ← loop (gate (seq a step)) n t
  return ⟨out, by
    intro f s normal
    rw [repeatEdit_eq]
    exact ⟨rfl, (ok f ((Usage.tick 2).cells.remaining s) normal).2⟩⟩

end Transform

inductive Draft where
  | edit (p : Edit) (sym : Transform p) (flow : Flow p)
  | exits (k : Option Answer → Option Answer)

def Draft.finish (d : Draft) (tail : Option Answer) : Option Answer :=
  match d with
  | .edit p sym _ => tail.map fun a =>
    answer a.upper (.seq p (.prim (.suffix a))) (do
      visit
      let ⟨t, ht⟩ ← a.formula
      let ⟨out, ok⟩ ← sym t
      return ⟨out, by
        intro f normal
        have pass := ok f 0 normal
        exact (ht _ pass.1).trans pass.2⟩)
  | .exits k => k tail

def Draft.seq (x y : Draft) : Draft :=
  match x, y with
  | .edit p a u, .edit q b v => .edit (.seq p (guarded q)) (.seq a (.gate b)) (.seq u v)
  | _, _ => .exits fun tail => x.finish (y.finish tail)

def Draft.branch (e : Expr) (x y : Draft) : Draft :=
  match x, y with
  | .edit p _ a, .edit q _ b =>
    .edit (.seq (.prim (.test e)) (.branch p q)) (fun _ => failure) (.branch e a b)
  | _, _ => .exits fun tail => do
    let l ← x.finish tail
    let r ← y.finish tail
    return answer (max l.upper r.upper) (.seq (.prim (.test e))
      (.branch (.seq (.prim (.suffix l)) (.prim (.widen (Nat.le_max_left ..))))
               (.seq (.prim (.suffix r)) (.prim (.widen (Nat.le_max_right ..)))))) (do
      visit
      let ⟨c,hc⟩ ← e.symbol
      let ⟨a, ha⟩ ← l.formula
      let ⟨b, hb⟩ ← r.formula
      (Term.select c a b).check
      return ⟨.select c a b, by
        intro f normal
        simp only [Prog.run, sem, Prog.thenRun, choose, Term.eval, ← hc, Expr.eval]
        split
        · exact ha f normal
        · exact hb f normal⟩)

/-- The parser keeps the payload small and independent of the types in `Prog`. -/
inductive Stmt where
  | skip
  | write (dst : String) (e : Expr)
  | mark (flag : Signal)
  | seq (x y : Stmt)
  | branch (e : Expr) (x y : Stmt)
  | rep (n : Nat) (body : Stmt)
  | ret (e : Expr)

def lower : Stmt → Option Draft
  | .skip => some (.edit .skip .skip (.normal (fun _ _ h => h)))
  | .write dst e => some (.edit (.prim (.write dst e)) (.write dst e) (.normal (fun _ _ h => h)))
  | .mark flag => some (.edit (.prim (.mark flag)) (fun _ => failure) (.mark flag))
  | .seq x y => return Draft.seq (← lower x) (← lower y)
  | .branch e x y => return Draft.branch e (← lower x) (← lower y)
  | .rep n body => do
    let .edit p sym flow ← lower body | none
    return .edit (repeatEdit n p flow) (.rep n sym flow) (.normal fun _ _ _ => rfl)
  | .ret e => some (.exits fun _ => some (answer e.upper (.prim (.ret e)) (do
    visit
    let ⟨t,h⟩ ← e.symbol
    t.check
    return ⟨t, fun f _ => h f.env⟩)))

end V2.Scalar.WordCode
