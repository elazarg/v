import V.WordRange

namespace V

deriving instance Ord for Bin, Cmp, WordTerm

namespace WordTerm

local instance : NeZero radix := ⟨by decide⟩

variable {k : Nat}

private def flagRight (op : Cmp) (a b : WordTerm k) : WordTerm k :=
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

private theorem eval_flagRight (xs : Vector Word k) (op : Cmp) (a b : WordTerm k) :
    (flagRight op a b).eval xs = op.evalWord (a.eval xs) (b.eval xs) := by
  unfold flagRight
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

private def reverseCmp : Cmp → Cmp
  | .eq => .eq | .ne => .ne
  | .lt => .gt | .le => .ge
  | .gt => .lt | .ge => .le

private theorem reverseCmp_eval (op : Cmp) (x y : Word) :
    (reverseCmp op).evalWord y x = op.evalWord x y := by
  cases op <;> simp [reverseCmp, Cmp.evalWord, Cmp.test] <;> grind

-- Use the same operand order for every comparison. Reversal changes
-- the operator, so complements test the same pair before mux flips arms.
-- Keep constants on the right for the zero and one rules.
private def shouldSwap (a b : WordTerm k) : Bool :=
  match a, b with
  | _, .lit _ => false
  | .lit _, _ => true
  | _, _ => compare a b == .gt

private def ordered (op : Cmp) (a b : WordTerm k) : WordTerm k :=
  match b with
  | .lit y =>
    let hi := a.upper
    if hi < y.val then .lit (op.evalWord 0 1)
    else if hi ≤ y.val ∧ (op = .le ∨ op = .gt) then .lit (op.evalWord 0 0)
    else flagRight op a b
  | _ => flagRight op a b

private theorem eval_ordered (xs : Vector Word k) (op : Cmp) (a b : WordTerm k) :
    (ordered op a b).eval xs = op.evalWord (a.eval xs) (b.eval xs) := by
  unfold ordered
  split
  · dsimp only
    split
    · rename_i y h
      have lt := Nat.lt_of_le_of_lt (a.eval_le xs) h
      cases op <;> simp [eval, Cmp.evalWord, Cmp.test, lt, Nat.ne_of_lt lt,
        Nat.le_of_lt lt, Nat.not_lt.mpr (Nat.le_of_lt lt), Nat.not_le.mpr lt] <;> decide
    · split
      · rename_i y _ h
        have le := Nat.le_trans (a.eval_le xs) h.1
        rcases h.2 with rfl | rfl <;> simp [eval, Cmp.evalWord, Cmp.test, le, Nat.not_lt.mpr le]
      · exact eval_flagRight ..
  · exact eval_flagRight ..

def flag (op : Cmp) (a b : WordTerm k) : WordTerm k :=
  if a = b then .lit (op.evalWord 0 0) else
  if shouldSwap a b then ordered (reverseCmp op) b a else ordered op a b

theorem eval_flag (xs : Vector Word k) (op : Cmp) (a b : WordTerm k) :
    (flag op a b).eval xs = op.evalWord (a.eval xs) (b.eval xs) := by
  unfold flag
  split
  · subst b; cases op <;> simp [eval, Cmp.evalWord, Cmp.test]
  split <;> simp only [eval_ordered, reverseCmp_eval]

private def chooseLit (w : Word) (a b : WordTerm k) := if w.val != 0 then a else b

private def muxBase (t a b : WordTerm k) : WordTerm k :=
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

private theorem eval_muxBase (xs : Vector Word k) (t a b : WordTerm k) :
    (muxBase t a b).eval xs = Word.select (t.eval xs) (a.eval xs) (b.eval xs) := by
  unfold muxBase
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

def onEdge (t : WordTerm k) (take : Bool) (v : WordTerm k) : WordTerm k :=
  match v with
  | .choose c y n => if t = c then (if take then y else n) else v
  | _ => v

theorem eval_onEdge (xs : Vector Word k) (t v : WordTerm k) :
    (onEdge t ((t.eval xs).val != 0) v).eval xs = v.eval xs := by
  unfold onEdge
  split
  · split
    · rename_i c y n eq
      subst t
      by_cases h : (c.eval xs).val != 0 <;> simp [h, eval, Word.select]
    · rfl
  · rfl

private def flatten : WordTerm k → WordTerm k
  | .choose t a b => .choose t (onEdge t true a) (onEdge t false b)
  | v => v

private theorem eval_flatten (xs : Vector Word k) (v : WordTerm k) :
    v.flatten.eval xs = v.eval xs := by
  unfold flatten
  split
  · rename_i t a b
    have ha := eval_onEdge xs t a
    have hb := eval_onEdge xs t b
    simp only [eval, Word.select]
    cases h : ((t.eval xs).val != 0) <;> simp_all
  · rfl

/-- Orient complementary guards at the selection, where the arms
    can be exchanged without assuming that every word is a flag. -/
def mux (t a b : WordTerm k) : WordTerm k :=
  flatten <| match t with
  | .cmp .ne x y => muxBase (.cmp .eq x y) b a
  | .cmp .ge x y => muxBase (.cmp .lt x y) b a
  | .cmp .gt x y => muxBase (.cmp .le x y) b a
  | _ => muxBase t a b

theorem eval_mux (xs : Vector Word k) (t a b : WordTerm k) :
    (mux t a b).eval xs = Word.select (t.eval xs) (a.eval xs) (b.eval xs) := by
  unfold mux
  rw [eval_flatten]
  split
  all_goals rw [eval_muxBase]
  all_goals first | rfl | (simp [eval, Cmp.evalWord, Cmp.test, Word.select]; split <;> simp_all <;> grind)

def arith (op : Bin) (a b : WordTerm k) : WordTerm k :=
  match a, b with
  | .lit x, .lit y => .lit (op.evalWord x y)
  | _, .lit y =>
    if y.val = 0 then
      match op with
      | .add | .sub | .mod => a
      | .mul | .div => .lit 0
    else
    if (op = .mul ∨ op = .div) ∧ y.val = 1 then a else .bin op a b
  | _, _ => .bin op a b

theorem eval_arith (xs : Vector Word k) (op : Bin) (a b : WordTerm k) :
    (arith op a b).eval xs = op.evalWord (a.eval xs) (b.eval xs) := by
  unfold arith
  split
  · rfl
  · split
    · rename_i h
      apply Fin.ext
      cases op <;> simp [Bin.evalWord, h, eval, Nat.mod_eq_of_lt (a.eval xs).isLt, Nat.add_mod_right]
    · split
      · rename_i h
        apply Fin.ext
        rcases h with ⟨rfl | rfl, hy⟩ <;>
          simp [Bin.evalWord, hy, eval, Nat.mod_eq_of_lt (a.eval xs).isLt]
      · rfl
  · rfl

def meet (a b : WordTerm k) : WordTerm k :=
  if a = b then a else
  if compare a b == .gt then .minimum b a else .minimum a b

theorem eval_meet (xs : Vector Word k) (a b : WordTerm k) :
    (meet a b).eval xs = min (a.eval xs) (b.eval xs) := by
  unfold meet
  split
  · subst b; apply Fin.ext; exact (Nat.min_self _).symm
  split
  · simp only [eval]; apply Fin.ext; exact Nat.min_comm _ _
  · rfl

/-- The word denoting a negative comparison must also agree with
    an implementation returning literal zero and one from its arms. -/
private def asFlag : WordTerm k → WordTerm k
  | .cmp .ne x y => .choose (.cmp .eq x y) (.lit 0) (.lit 1)
  | .cmp .ge x y => .choose (.cmp .lt x y) (.lit 0) (.lit 1)
  | .cmp .gt x y => .choose (.cmp .le x y) (.lit 0) (.lit 1)
  | t => t

private theorem eval_asFlag (xs : Vector Word k) (t : WordTerm k) :
    t.asFlag.eval xs = t.eval xs := by
  have flag01 (op : Cmp) (x y : WordTerm k) :
      (mux (.cmp op x y) (.lit 1) (.lit 0)).eval xs = (cmp op x y).eval xs := by
    rw [eval_mux]
    simp only [eval, Cmp.evalWord, Word.select]
    split <;> rfl
  unfold asFlag
  split
  · exact flag01 .ne _ _
  · exact flag01 .ge _ _
  · exact flag01 .gt _ _
  · rfl

/-- Normalize only the result formula. Eager and guarded implementations
    retain their own prices even when they have the same answer. -/
def normalizeWith (shrink : WordTerm k → WordTerm k) (args : Vector (WordTerm k) j) :
    WordTerm j → WordTerm k
  | .bin op a b => shrink (arith op (normalizeWith shrink args a) (normalizeWith shrink args b))
  | .cmp op a b => asFlag (flag op (normalizeWith shrink args a) (normalizeWith shrink args b))
  | .minimum a b => meet (normalizeWith shrink args a) (normalizeWith shrink args b)
  | .choose c a b => mux (normalizeWith shrink args c) (normalizeWith shrink args a) (normalizeWith shrink args b)
  | .arg i => args[i]
  | .lit w => .lit w

theorem eval_normalizeWith (xs : Vector Word k) (shrink : WordTerm k → WordTerm k)
    (sound : ∀ v, (shrink v).eval xs = v.eval xs) (args : Vector (WordTerm k) j) (t : WordTerm j) :
    (normalizeWith shrink args t).eval xs = t.eval (args.map (eval xs)) := by
  induction t <;> simp [normalizeWith, eval, eval_arith, eval_asFlag, eval_flag, eval_mux, eval_meet, *]

def normalize (t : WordTerm k) := normalizeWith id (Vector.ofFn arg) t

theorem eval_normalize (xs : Vector Word k) (t : WordTerm k) :
    t.normalize.eval xs = t.eval xs :=
  by
    have h : (Vector.ofFn arg).map (eval xs) = xs := by ext; simp [eval]
    simpa only [h, normalize] using eval_normalizeWith xs id (fun _ => rfl) (Vector.ofFn arg) t

theorem equivalent {a b : WordTerm k} (h : a.normalize = b.normalize) (xs : Vector Word k) :
    a.eval xs = b.eval xs := by rw [← a.eval_normalize xs, h, eval_normalize]

end WordTerm
end V
