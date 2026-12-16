import V.WordTerm

namespace V

deriving instance Ord for Bin, Cmp, WordTerm

namespace WordTerm

local instance : NeZero radix := ⟨by decide⟩

variable {k : Nat}

private def flag (op : Cmp) (a b : WordTerm k) : WordTerm k :=
  match a, b with
  | .lit x, .lit y => .lit (op.evalWord x y)
  | _, .lit y =>
    if y.val = 0 then
      match op with
      | .eq | .le => .choose a (.lit 0) (.lit 1)
      | .ne | .gt => .choose a (.lit 1) (.lit 0)
      | _ => .cmp op a b
    else if y.val = 1 then
      match op with
      | .lt => .choose a (.lit 0) (.lit 1)
      | .ge => .choose a (.lit 1) (.lit 0)
      | _ => .cmp op a b
    else .cmp op a b
  | _, _ => .cmp op a b

private theorem eval_flag (xs : Vector Word k) (op : Cmp) (a b : WordTerm k) :
    (flag op a b).eval xs = op.evalWord (a.eval xs) (b.eval xs) := by
  unfold flag
  split
  · rfl
  · split
    · rename_i h
      cases op <;> simp [eval, Cmp.evalWord, Cmp.test, Word.select, h]
      all_goals (repeat' split) <;> first | rfl | (exfalso; grind)
    · split
      · rename_i h
        cases op <;> simp [eval, Cmp.evalWord, Cmp.test, Word.select, h]
        all_goals (repeat' split) <;> first | rfl | (exfalso; grind)
      · rfl
  · rfl

private def chooseLit (w : Word) (a b : WordTerm k) := if w.val != 0 then a else b

private def mux (t a b : WordTerm k) : WordTerm k :=
  if a = b then a else
  match t with
  | .lit w => chooseLit w a b
  | .choose c (.lit x) (.lit y) => .choose c (chooseLit x a b) (chooseLit y a b)
  | .cmp .. => if a = .lit 1 ∧ b = .lit 0 then t else .choose t a b
  | _ => .choose t a b

private theorem eval_chooseLit (xs : Vector Word k) (w : Word) (a b : WordTerm k) :
    (chooseLit w a b).eval xs = Word.select w (a.eval xs) (b.eval xs) := by
  unfold chooseLit Word.select
  split <;> rfl

private theorem eval_mux (xs : Vector Word k) (t a b : WordTerm k) :
    (mux t a b).eval xs = Word.select (t.eval xs) (a.eval xs) (b.eval xs) := by
  unfold mux
  split
  · subst b; simp [Word.select]
  split
  · exact eval_chooseLit ..
  · simp only [eval, eval_chooseLit, Word.select]
    split <;> rfl
  · split
    · rename_i h
      rcases h with ⟨rfl, rfl⟩
      simp only [eval, Cmp.evalWord, Word.select]
      split <;> rfl
    · rfl
  · rfl

private def arith (op : Bin) (a b : WordTerm k) : WordTerm k :=
  match a, b with
  | .lit x, .lit y => .lit (op.evalWord x y)
  | _, .lit y =>
    if op = .add ∧ y.val = 0 then a else
    if (op = .mul ∨ op = .div) ∧ y.val = 1 then a else .bin op a b
  | _, _ => .bin op a b

private theorem eval_arith (xs : Vector Word k) (op : Bin) (a b : WordTerm k) :
    (arith op a b).eval xs = op.evalWord (a.eval xs) (b.eval xs) := by
  unfold arith
  split
  · rfl
  · split
    · rename_i h
      apply Fin.ext
      simp [Bin.evalWord, h.1, h.2, eval, Nat.mod_eq_of_lt (a.eval xs).isLt]
    · split
      · rename_i h
        apply Fin.ext
        rcases h with ⟨rfl | rfl, hy⟩ <;>
          simp [Bin.evalWord, hy, eval, Nat.mod_eq_of_lt (a.eval xs).isLt]
      · rfl
  · rfl

private def meet (a b : WordTerm k) : WordTerm k :=
  if a = b then a else
  if compare a b == .gt then .minimum b a else .minimum a b

private theorem eval_meet (xs : Vector Word k) (a b : WordTerm k) :
    (meet a b).eval xs = min (a.eval xs) (b.eval xs) := by
  unfold meet
  split
  · subst b; apply Fin.ext; exact (Nat.min_self _).symm
  split
  · simp only [eval]; apply Fin.ext; exact Nat.min_comm _ _
  · rfl

/-- Normalize only the result formula. Eager and guarded implementations
    retain their own prices even when they have the same answer. -/
def normalize : WordTerm k → WordTerm k
  | .bin op a b => arith op a.normalize b.normalize
  | .cmp op a b => flag op a.normalize b.normalize
  | .minimum a b => meet a.normalize b.normalize
  | .choose c a b => mux c.normalize a.normalize b.normalize
  | .arg i => .arg i
  | .lit w => .lit w

theorem eval_normalize (xs : Vector Word k) (t : WordTerm k) :
    t.normalize.eval xs = t.eval xs := by
  induction t <;> simp [normalize, eval, eval_arith, eval_flag, eval_mux, eval_meet, *]

theorem equivalent {a b : WordTerm k} (h : a.normalize = b.normalize) (xs : Vector Word k) :
    a.eval xs = b.eval xs := by rw [← a.eval_normalize xs, h, eval_normalize]

end WordTerm
end V
