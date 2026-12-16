import V.WordCore
import V.SourceOps

namespace V

/-- Decompose successful compiler checks without imposing any conditions on
    the diagnostics returned for rejected programs. -/
theorem bind_ok {x : Except String α} {f : α → Except String β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

namespace WordCore

variable (names : List String)

/-- The count elaborator specializes division by a positive literal. In a
    word frame its result is precisely the ordinary binary operation. -/
theorem binary_eq (op : Bin) (a b : Expr) :
    expression names (.bin op a b) = (do
      return Value.binary op (← expression names a) (← expression names b)) := by
  unfold expression
  by_cases h : ∃ d, op = .div ∧ b = .lit (d + 1)
  · obtain ⟨d, rfl, rfl⟩ := h
    rw [Expr.scalar.eq_5, Expr.scalar.eq_1]
    rfl
  · rw [Expr.scalar.eq_6 _ _ _ _ (fun d ho hb => h ⟨d, ho, hb⟩)]
    rfl

theorem compare_eq (op : Cmp) (a b : Expr) :
    expression names (.compare op a b) = (do
      return Value.compare op (← expression names a) (← expression names b)) := by
  unfold expression; rw [Expr.scalar.eq_7]; rfl

theorem minimum_eq (a b : Expr) :
    expression names (.min a b) = (do
      return Value.minimum (← expression names a) (← expression names b)) := by
  unfold expression; rw [Expr.scalar.eq_4]; rfl

theorem select_eq (c a b : Expr) :
    expression names (.select c a b) = (do
      return Value.select (← expression names c) (← expression names a) (← expression names b)) := by
  unfold expression; rw [Expr.scalar.eq_8]; rfl

abbrev inputs (es : List Expr) := Expr.scalarArgs (context names) es

theorem inputs_cons (a : Expr) (es : List Expr) :
    inputs names (a :: es) = (do return (← expression names a) :: (← inputs names es)) := by
  unfold inputs expression; rw [Expr.scalarArgs]; rfl

theorem invoke_eq (id : String) (es : List Expr) (f : WordCode) :
    expression names (.invoke id es (some f)) = (do
      let args ← inputs names es
      if h : args.length = f.params.length then
        return Value.invoke f ⟨args.toArray, by simpa using h⟩
      else throw s!"wrong number of arguments for word function '{id}'") := by
  unfold expression; rw [Expr.scalar.eq_9]; rfl

end WordCore

namespace WordSource

variable (names : List String) (xs : Vector Word names.length)

mutual
/-- Evaluate resolved expression syntax without lowering to the core. Invalid
    literals, missing slots, length reads and ill-formed calls have no result.
    The only observation of a called provider is its reference interpreter. -/
def eval : Expr → Option (Word × Nat)
  | .lit n => return (← Word.ofNat? n, 1)
  | .var name => return (← xs[names.idxOf name]?, 1)
  | .length _ => none
  | .bin op a b => do
    let (x, i) ← eval a
    let (y, j) ← eval b
    return (arithmetic op x y, i + j + 1)
  | .compare op a b => do
    let (x, i) ← eval a
    let (y, j) ← eval b
    return (flag op x y, i + j + 1)
  | .min a b => do
    let (x, i) ← eval a
    let (y, j) ← eval b
    return (smaller x y, i + j + 1)
  | .select c a b => do
    let (t, i) ← eval c
    let (x, j) ← eval a
    let (y, k) ← eval b
    return (mux t x y, i + j + k + 1)
  | .invoke _ _ none => none
  | .invoke _ es (some f) => do
    let (ws, i) ← args es
    if h : ws.length = f.params.length then
      let (w, j) := f.interpret ⟨ws.toArray, by simpa using h⟩
      return (w, i + j)
    else none
termination_by structural e => e

def args : List Expr → Option (List Word × Nat)
  | [] => some ([], 0)
  | e :: es => do
    let (w, i) ← eval e
    let (ws, j) ← args es
    return (w :: ws, i + j)
termination_by structural es => es
end

open WordCore

private def Sound (e : Expr) : Prop :=
  ∀ v, expression names e = .ok v → v.code.cost = e.cost ∧
    ∀ xs, eval names xs e = some ((v.code.run xs).val, (v.code.run xs).spent)

private def SoundArgs (es : List Expr) : Prop :=
  ∀ vs, inputs names es = .ok vs → (Value.arguments vs).cost = Expr.argsCost es ∧
    ∀ xs, args names xs es = some (((Value.arguments vs).run xs).val.val,
                                    ((Value.arguments vs).run xs).spent)

private theorem sound (e : Expr) : Sound names e := by
  induction e using Expr.rec (motive_2 := SoundArgs names) with
  | lit n =>
    intro v ok
    change (Borrow.wordLiteral n).map _ = Except.ok v at ok
    unfold Borrow.wordLiteral at ok
    cases h : Word.ofNat? n <;> rw [h] at ok
    · contradiction
    · cases ok
      exact ⟨rfl, fun xs => by rw [eval, h]; rfl⟩
  | var id =>
    intro v ok
    change (Borrow.wordSlot names id).map Value.slot = Except.ok v at ok
    unfold Borrow.wordSlot at ok
    dsimp only at ok
    split at ok
    · rename_i h
      cases ok
      exact ⟨rfl, fun xs => by rw [eval, getElem?_pos xs _ h]; rfl⟩
    · contradiction
  | length => intro v ok; contradiction
  | bin op a b ia ib | compare op a b ia ib | min a b ia ib =>
    intro v ok
    simp only [binary_eq, compare_eq, minimum_eq, bind_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨x, hx, y, hy, rfl⟩ := ok
    obtain ⟨cx, ex⟩ := ia _ hx
    obtain ⟨cy, ey⟩ := ib _ hy
    constructor
    · rw [Expr.cost, ← cx, ← cy]; rfl
    · intro xs
      rw [eval, ex, ey]
      simp only [bind, Option.bind]
      first | rw [arithmetic_eq] | rw [flag_eq] | rw [smaller_eq]
      rfl
  | select c a b ic ia ib =>
    intro v ok
    simp only [select_eq, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨t, ht, x, hx, y, hy, rfl⟩ := ok
    obtain ⟨ct, et⟩ := ic _ ht
    obtain ⟨cx, ex⟩ := ia _ hx
    obtain ⟨cy, ey⟩ := ib _ hy
    constructor
    · rw [Expr.cost, ← ct, ← cx, ← cy]; rfl
    · intro xs; rw [eval, et, ex, ey]; simp only [mux_eq]; rfl
  | nil =>
    intro vs ok
    change Except.ok [] = Except.ok vs at ok
    cases ok
    exact ⟨rfl, fun _ => rfl⟩
  | cons e es ih it =>
    intro vs ok
    simp only [inputs_cons, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨v, hv, rest, hr, rfl⟩ := ok
    obtain ⟨cv, ev⟩ := ih _ hv
    obtain ⟨cr, er⟩ := it _ hr
    constructor
    · rw [Expr.argsCost, ← cv, ← cr]; rfl
    · intro xs; rw [args, ev, er]; rfl
  | invoke id es code ih =>
    intro v ok
    cases code with
    | none => contradiction
    | some f =>
      rw [invoke_eq, bind_ok] at ok
      obtain ⟨vs, hvs, ok⟩ := ok
      obtain ⟨cost, result⟩ := ih _ hvs
      split at ok
      · rename_i arity
        cases ok
        constructor
        · simp only [Expr.cost, Value.invoke, Core.Code.seq, Vector.toList_mk, List.toList_toArray,
            cost]
          rfl
        · intro xs
          rw [eval, result]
          have h := ((Value.arguments vs).run xs).val.property.trans arity
          simp only [bind, Option.bind, dite_eq_left h, ← f.adequate, Value.invoke, Vector.toList_mk,
            List.toList_toArray]
          rfl
      · contradiction

theorem adequate {e : Expr} {v : Value names.length} (ok : expression names e = .ok v) :
    v.code.cost = e.cost ∧ ∀ xs, eval names xs e =
      some ((v.code.run xs).val, (v.code.run xs).spent) :=
  sound names e v ok

end WordSource
end V
