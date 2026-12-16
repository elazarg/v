import V.WordSource
import V.WordPostcondition

namespace V.Relink

open WordCore Borrow.Table

/-- Successful compilation is preserved. A cheaper replacement may run
    longer on one input, so compare static ceilings and returned data. -/
def Sim (R : α → α → Prop) (x y : Except String α) : Prop :=
  ∀ a, x = .ok a → ∃ b, y = .ok b ∧ R a b

namespace Sim

theorem same {R : α → α → Prop} (r : ∀ x, R x x) (x : Except String α) : Sim R x x :=
  fun a h => ⟨a, h, r _⟩

theorem ret {R : α → α → Prop} {x y : α} (h : R x y) :
    Sim R (pure x) (pure y) := by
  intro a ha
  cases ha
  exact ⟨y, rfl, h⟩

theorem bind {R : α → α → Prop} {S : β → β → Prop} {x y : Except String α}
    {f g : α → Except String β} (a : Sim R x y)
    (step : ∀ x y, R x y → Sim S (f x) (g y)) :
    Sim S (x >>= f) (y >>= g) := by
  intro b ok
  obtain ⟨v, hv, hf⟩ := bind_ok.mp ok
  obtain ⟨w, hw, r⟩ := a v hv
  obtain ⟨z, hz, s⟩ := step v w r _ hf
  exact ⟨z, bind_ok.mpr ⟨w, hw, hz⟩, s⟩

end Sim

variable {k : Nat}

structure Values (a b : Value k) : Prop where
  cost : b.code.cost ≤ a.code.cost
  same : ∀ xs, (a.code.run xs).val = (b.code.run xs).val

def Expression (a b : Expr) : Prop :=
  ∀ names, Sim Values (expression names a) (expression names b)

private structure Args (a b : List (Value k)) : Prop where
  length : a.length = b.length
  cost : (Value.arguments b).cost ≤ (Value.arguments a).cost
  same : ∀ xs, ((Value.arguments a).run xs).val.val = ((Value.arguments b).run xs).val.val

private def Inputs (a b : List Expr) : Prop :=
  ∀ names, Sim Args (inputs names a) (inputs names b)

theorem Expression.refl (e : Expr) : Expression e e :=
  fun _ => Sim.same (fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩) _

private theorem cons {a b : Expr} {as bs : List Expr} (h : Expression a b)
    (t : Inputs as bs) : Inputs (a :: as) (b :: bs) := by
  intro names
  rw [inputs_cons, inputs_cons]
  apply (h names).bind
  intro x y e
  apply (t names).bind
  intro xs ys r
  apply Sim.ret
  refine ⟨by rw [List.length_cons, List.length_cons, r.length],
    Nat.add_le_add_right (Nat.add_le_add e.cost r.cost) 0, fun v => ?_⟩
  change (x.code.run v).val :: ((Value.arguments xs).run v).val.val =
    (y.code.run v).val :: ((Value.arguments ys).run v).val.val
  rw [e.same, r.same]

private theorem binary {a b c d : Expr} (op : Bin) (l : Expression a b) (r : Expression c d) :
    Expression (.bin op a c) (.bin op b d) := by
  intro names
  rw [binary_eq, binary_eq]
  apply (l names).bind
  intro x y h
  apply (r names).bind
  intro u v g
  apply Sim.ret
  refine ⟨Nat.add_le_add_right (Nat.add_le_add h.cost g.cost) 1, fun xs => ?_⟩
  exact congr (congrArg op.evalWord (h.same xs)) (g.same xs)

private theorem compare {a b c d : Expr} (op : Cmp) (l : Expression a b) (r : Expression c d) :
    Expression (.compare op a c) (.compare op b d) := by
  intro names
  rw [compare_eq, compare_eq]
  apply (l names).bind
  intro x y h
  apply (r names).bind
  intro u v g
  apply Sim.ret
  refine ⟨Nat.add_le_add_right (Nat.add_le_add h.cost g.cost) 1, fun xs => ?_⟩
  exact congr (congrArg op.evalWord (h.same xs)) (g.same xs)

private theorem minimum {a b c d : Expr} (l : Expression a b) (r : Expression c d) :
    Expression (.min a c) (.min b d) := by
  intro names
  rw [minimum_eq, minimum_eq]
  apply (l names).bind
  intro x y h
  apply (r names).bind
  intro u v g
  apply Sim.ret
  refine ⟨Nat.add_le_add_right (Nat.add_le_add h.cost g.cost) 1, fun xs => ?_⟩
  exact congr (congrArg min (h.same xs)) (g.same xs)

private theorem choose {a b c d t u : Expr} (q : Expression t u) (l : Expression a b)
    (r : Expression c d) : Expression (.select t a c) (.select u b d) := by
  intro names
  rw [select_eq, select_eq]
  apply (q names).bind
  intro test test' ht
  apply (l names).bind
  intro x y h
  apply (r names).bind
  intro m n g
  apply Sim.ret
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ht.cost h.cost) g.cost) 1,
    fun xs => ?_⟩
  change Word.select (test.code.run xs).val (x.code.run xs).val (m.code.run xs).val =
    Word.select (test'.code.run xs).val (y.code.run xs).val (n.code.run xs).val
  rw [ht.same, h.same, g.same]

private theorem call {as bs : List Expr} {f g : WordCode} {t : WordTerm f.params.length}
    (name : String) (h : WordReplacement f g) (published : f.resultEq = some t)
    (args : Inputs as bs) : Expression (.invoke name as (some f)) (.invoke name bs (some g)) := by
  intro names
  rw [invoke_eq, invoke_eq]
  apply (args names).bind
  intro xs ys hs
  split
  · rename_i len
    have other := hs.length.symm.trans (len.trans h.arity.symm)
    rw [dite_eq_left other]
    apply Sim.ret
    constructor
    · simp only [Value.invoke, Core.Code.seq, Core.Code.pure, Vector.toList_mk, List.toList_toArray]
      exact Nat.add_le_add hs.cost h.price
    · intro vars
      simp only [Value.invoke, Vector.toList_mk, List.toList_toArray]
      let a := ((Value.arguments xs).run vars).val
      let b := ((Value.arguments ys).run vars).val
      change f.read ⟨a.val.toArray, by simp [a.property, len]⟩ =
        g.read ⟨b.val.toArray, by simp [b.property, other]⟩
      rw [h.same_result published]
      congr 1
      apply Vector.toList_inj.mp
      simpa only [Vector.toList_cast, Vector.toList_mk, List.toList_toArray] using hs.same vars
  · intro _ ok; contradiction

/-- The original call sites already carry closed implementations, including
    any helpers private to the defining module. Check the specific code at
    each site against its proposed binding in the candidate environment. -/
def Verified (env : WordEnv) (e : Expr) : Prop :=
  ∀ b, env.resolve e = .ok b → Expression e b

private def VerifiedArgs (env : WordEnv) (es : List Expr) : Prop :=
  ∀ bs, es.mapM env.resolve = .ok bs → Inputs es bs

mutual
def verify (env : WordEnv) : (e : Expr) → Except String (PLift (Verified env e))
  | .lit n | .var n | .length n => return ⟨by
      intro b ok
      rw [WordEnv.resolve] at ok
      cases ok
      exact Expression.refl _⟩
  | .bin op a b => do
    let ⟨ha⟩ ← verify env a
    let ⟨hb⟩ ← verify env b
    return ⟨by
      intro e ok
      simp only [WordEnv.resolve, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨x, hx, y, hy, rfl⟩ := ok
      exact binary op (ha _ hx) (hb _ hy)⟩
  | .compare op a b => do
    let ⟨ha⟩ ← verify env a
    let ⟨hb⟩ ← verify env b
    return ⟨by
      intro e ok
      simp only [WordEnv.resolve, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨x, hx, y, hy, rfl⟩ := ok
      exact compare op (ha _ hx) (hb _ hy)⟩
  | .min a b => do
    let ⟨ha⟩ ← verify env a
    let ⟨hb⟩ ← verify env b
    return ⟨by
      intro e ok
      simp only [WordEnv.resolve, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨x, hx, y, hy, rfl⟩ := ok
      exact minimum (ha _ hx) (hb _ hy)⟩
  | .select t a b => do
    let ⟨ht⟩ ← verify env t
    let ⟨ha⟩ ← verify env a
    let ⟨hb⟩ ← verify env b
    return ⟨by
      intro e ok
      simp only [WordEnv.resolve, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨c, hc, x, hx, y, hy, rfl⟩ := ok
      exact choose (ht _ hc) (ha _ hx) (hb _ hy)⟩
  | .invoke name _ none => throw s!"unlinked reference word '{name}'"
  | .invoke name es (some f) => do
    match published : f.resultEq, found : env[name]? with
    | none, _ => throw s!"reference word '{name}' has no exact result contract"
    | _, none => throw s!"candidate has no word function '{name}'"
    | some _, some (_, g) =>
      let ⟨h⟩ ← (WordReplacement.check f g).mapError fun msg => s!"in {name}: {msg}"
      let ⟨hs⟩ ← verifyArgs env es
      return ⟨by
        intro e ok
        rw [WordEnv.resolve, found] at ok
        simp only [pure, Except.pure] at ok
        split at ok
        · simp only [bind_ok, Except.ok.injEq] at ok
          obtain ⟨_, _, args, ha, rfl⟩ := ok
          exact call name h published (hs _ ha)
        · obtain ⟨_, bad, _⟩ := ok⟩
termination_by structural e => e

private def verifyArgs (env : WordEnv) : (es : List Expr) → Except String (PLift (VerifiedArgs env es))
  | [] => return ⟨by
      intro bs ok
      rw [List.mapM_nil] at ok
      cases ok
      intro names
      change Sim Args (Except.ok []) (Except.ok [])
      exact Sim.ret ⟨rfl, Nat.le_refl _, fun _ => rfl⟩⟩
  | e :: es => do
    let ⟨h⟩ ← verify env e
    let ⟨t⟩ ← verifyArgs env es
    return ⟨by
      intro bs ok
      simp only [List.mapM_cons, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨x, hx, xs, hxs, rfl⟩ := ok
      exact cons (h _ hx) (t _ hxs)⟩
termination_by structural es => es
end

end V.Relink
