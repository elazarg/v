import V.Linear

namespace V.Linear
open Owned

variable {k : Nat} {A B : Type} [Footprint A] [Footprint B] [Tagged A] [Tagged B]

/- All price coefficients are nonnegative, including those of products.
   Consequently a pointwise increase of the word arguments can only raise
   a price. This need not preserve an edge's logical conditions. -/
private def WordsLE (xs ys : Vector Word k) : Prop :=
  ∀ i : Fin k, xs[i.val].val ≤ ys[i.val].val

variable {xs ys : Vector Word k}

private theorem Form.monoWords (f : Form k) (c : Nat) (h : WordsLE xs ys) :
    f.eval c xs ≤ f.eval c ys := by
  apply Nat.add_le_add_left
  induction List.finRange k with
  | nil => exact Nat.le_refl _
  | cons i _ ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (h i)) ih

private theorem Time.monoWords (p : Time k) (c : Nat) (h : WordsLE xs ys) :
    p.eval c xs ≤ p.eval c ys := by
  have atom (a : Atom k) : a.eval c xs ≤ a.eval c ys := by
    cases a with
    | capacity => exact Nat.le_refl _
    | param i => exact h i
  apply Nat.add_le_add (p.linear.monoWords c h)
  induction p.terms with
  | nil => exact Nat.le_refl _
  | cons t _ ih =>
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (atom t.1.1)) (atom t.1.2)) ih

private theorem Upper.monoWords (u : Upper k) (c : Nat) (h : WordsLE xs ys) :
    u.eval c xs ≤ u.eval c ys := by
  let peak := fun (fs : List (Time k)) (ws : Vector Word k) =>
    fs.foldr (fun f n => max (f.eval c ws) n) 0
  change peak (u.head :: u.tail) xs ≤ peak (u.head :: u.tail) ys
  induction u.head :: u.tail with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    change max (t.eval c xs) (peak ts xs) ≤ max (t.eval c ys) (peak ts ys)
    have := t.monoWords c h
    omega

omit [Tagged A] [Tagged B] in
private theorem Effect.Covers.monoWords {x : A} {s : Nat} {r : Receipt x B s} {e : Effect k}
    (he : e.Covers xs r) (h : WordsLE xs ys) : e.Covers ys r := by
  obtain ⟨grant, debit, peak, growth, depth⟩ := he
  exact ⟨Nat.le_trans grant (e.grant.monoWords _ h),
    Nat.le_trans debit (Nat.add_le_add_left (e.debit.monoWords _ h) _),
    Nat.le_trans peak (e.peak.monoWords _ h),
    Nat.le_trans growth (Nat.add_le_add_left (e.growth.monoWords _ h) _), depth⟩

private def extend (w : Word) (args : Vector Word k) : Vector Word (k+1) :=
  Vector.ofFn (Fin.cases w fun i => args[i.val])

private def prices (cap : Operand k) : Vector (Operand k) (k+1) :=
  Vector.ofFn (Fin.cases cap Operand.param)

private theorem extend_le {w : Word} {cap : Operand k} (h : w.val ≤ (cap.read xs).val) :
    WordsLE (extend w xs) ((prices cap).map (Operand.read xs)) := by
  intro i
  simp only [extend, prices, Vector.getElem_map, Vector.getElem_ofFn, Fin.eta]
  cases i using Fin.cases with
  | zero => exact h
  | succ i => simp [Operand.read]

/-- A zero or fitting request need not have a zero or fitting upper
    bound. Keep those tests only on operands with exact values. -/
private def outer : Operand (k+1) → Option (Operand k)
  | .lit w => some (.lit w)
  | .param i => Fin.cases none (fun j => some (.param j)) i

/-- Positivity and refusal, on the other hand, are upward closed. -/
private def Facts.outerScope (f : Facts (k+1)) (cap : Operand k) : Facts k :=
  ⟨f.zero.filterMap outer, f.positive.map (Operand.pass (prices cap)),
   f.fits.filterMap outer, f.refused.map (Operand.pass (prices cap)), f.stable⟩

private theorem Facts.Holds.outerScope {w : Word} {f : Facts (k+1)} {a b : Nat}
    (h : f.Holds (extend w xs) a b) {cap : Operand k} (bound : w.val ≤ (cap.read xs).val) :
    (f.outerScope cap).Holds xs a b := by
  have raise {l : List (Operand (k+1))} {n : Nat}
      (test : ∀ i ∈ l, n < (i.read (extend w xs)).val) :
      ∀ j ∈ l.map (Operand.pass (prices cap)), n < (j.read xs).val := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    rw [Operand.read_pass]
    apply Nat.lt_of_lt_of_le (test i hi)
    cases i with
    | lit => exact Nat.le_refl _
    | param i => exact extend_le bound i
  have keep {l : List (Operand (k+1))} (P : Nat → Prop)
      (test : ∀ i ∈ l, P (i.read (extend w xs)).val) :
      ∀ j ∈ l.filterMap outer, P (j.read xs).val := by
    intro j hj
    obtain ⟨i, hi, eq⟩ := List.mem_filterMap.mp hj
    have same : i.read (extend w xs) = j.read xs := by
      cases i with
      | lit => simp [outer] at eq; subst j; rfl
      | param i =>
        cases i using Fin.cases <;> simp [outer] at eq
        subst j
        simp [Operand.read, extend]
    rw [← same]
    exact test i hi
  obtain ⟨zero, pos, fits, refused, stable⟩ := h
  exact ⟨keep (· = 0) zero, raise pos, keep (· ≤ a) fits, raise refused, stable⟩

def Flow.closeWord (cap : Operand k) (flow : Flow (k+1)) : Flow k :=
  ⟨flow.edges.map fun (p,e) => (p, { e.pass (prices cap) with facts := e.facts.outerScope cap })⟩

private theorem Flow.Covers.closeWord {x : A} {s : Nat} {r : Receipt x B s}
    {flow : Flow (k+1)} {cap : Operand k} {w : Word}
    (h : flow.Covers (extend w xs) r) (bound : w.val ≤ (cap.read xs).val) :
    (flow.closeWord cap).Covers xs r := by
  obtain ⟨p, e, mem, path, he, facts⟩ := h
  exact ⟨p, { e.pass (prices cap) with facts := e.facts.outerScope cap },
    List.mem_map.mpr ⟨_, mem, rfl⟩, path, (he.monoWords (extend_le bound)).pass,
    facts.outerScope bound⟩

def Code.wordLimit : Operand k := .lit ⟨radix - 1, by decide⟩

theorem Code.withinLimit (w : Word) (env : Vector Word k) :
    w.val ≤ (wordLimit.read env).val :=
  Nat.le_sub_one_of_lt w.isLt

/-- Read the owner once, then run the body with the result at parameter
    zero. Like the other immutable arguments it occupies no owned cells.
    Prices use the cap. Runtime control flow uses the exact value. -/
def Code.bindWord {a b : Port} (read : Vector Word k → a.El → Word) (cap : Operand k)
    (bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val) (cost : Nat)
    (body : Body (k+1) a b) : Body k a b :=
  charge 0 ⟨body.flow.closeWord cap, fun args x s gate => do
    let ⟨r, h⟩ ← body.run (extend (read args x) args) x s gate
    return ⟨r, h.closeWord (bound args x)⟩⟩ cost

/-- The test tags the unchanged owner so ordinary branch composition
    can match each arm with its own fact about the operand. -/
private def Code.testZero (op : Operand k) : Code k A (A ⊕ A) :=
  ⟨⟨[(.push false, { facts := { zero := [op], stable := true } }),
     (.push true, { facts := { positive := [op], stable := true } })]⟩,
   fun xs x _ _ =>
    if h : (op.read xs).val = 0 then
      .ok ⟨⟨.inl x, 0, 0, 0, 0, 0, rfl, Nat.le_refl _, Nat.zero_le _, 0, Nat.zero_le _⟩,
        ⟨_, _, List.mem_cons_self, Path.push_rel false,
         by simp [Effect.Covers, cells], by simp [Facts.Holds, room, h]⟩⟩
    else
      .ok ⟨⟨.inr x, 0, 0, 0, 0, 0, rfl, Nat.le_refl _, Nat.zero_le _, 0, Nat.zero_le _⟩,
        ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self, Path.push_rel true,
         by simp [Effect.Covers, cells], by simp [Facts.Holds, room, Nat.pos_of_ne_zero h]⟩⟩⟩

/-- Inspect one word for one step, without opening a call frame. -/
def Code.ifZero {a b : Port} (op : Operand k) (yes no : Body k a b) : Body k a b :=
  charge 0 ((testZero op).seq (branch yes no))

end V.Linear
