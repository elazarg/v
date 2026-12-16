import V.LinearAffine

namespace V.Linear
open Owned

variable {k : Nat} {A B : Type} [Footprint A] [Footprint B] [Tagged A] [Tagged B]

variable {xs ys : Vector Word k}

omit [Tagged A] [Tagged B] in
private theorem Effect.Covers.monoWords {x : A} {s : Nat} {r : Receipt x B s} {e : Effect k}
    (he : e.Covers xs r) (h : WordsLE xs ys) : e.Covers ys r := by
  obtain ⟨grant, debit, peak, growth, depth⟩ := he
  exact ⟨Nat.le_trans grant (e.grant.monoWords _ h),
    Nat.le_trans debit (Nat.add_le_add_left (e.debit.monoWords _ h) _),
    Nat.le_trans peak (e.peak.monoWords _ h),
    Nat.le_trans growth (Nat.add_le_add_left (e.growth.monoWords _ h) _), depth⟩

/-- Read a frame extended at the front in constant time. Fin.cases
    reduces by induction on the index on the pinned compiler. -/
@[inline] def atExtended (head : α) (tail : Fin k → α) : Fin (k+1) → α
  | ⟨0, _⟩ => head
  | ⟨i+1, h⟩ => tail ⟨i, Nat.lt_of_succ_lt_succ h⟩

@[simp] theorem atExtended_succ (head : α) (tail : Fin k → α) (i : Fin k) :
    atExtended head tail i.succ = tail i := rfl

@[simp] theorem atExtended_zero (head : α) (tail : Fin k → α) :
    atExtended head tail 0 = head := rfl

def extend (w : Word) (args : Vector Word k) : Vector Word (k+1) :=
  Vector.ofFn (atExtended w fun i => args[i.val])

def prices (cap : Operand k) : Vector (Operand k) (k+1) :=
  Vector.ofFn (atExtended cap Operand.param)

theorem extend_le {w : Word} {cap : Operand k} (h : w.val ≤ (cap.read xs).val) :
    WordsLE (extend w xs) ((prices cap).map (Operand.read xs)) := by
  intro i
  simp only [extend, prices, Vector.getElem_map, Vector.getElem_ofFn, Fin.eta]
  cases i using Fin.cases with
  | zero => exact h
  | succ i => simp [Operand.read]

def zeroOperand : Operand k := .lit ⟨0, by decide⟩

-- A fact names one operand. Avoid constructing a whole substitution
-- vector for it, especially when the list of facts is empty.
private def Operand.close (cap : Operand k) : Operand (k+1) → Operand k
  | .lit x => .lit x
  | .param i => atExtended cap Operand.param i

private theorem Operand.close_eq (cap : Operand k) (x : Operand (k+1)) :
    Operand.close cap x = x.pass (prices cap) := by
  cases x <;> simp [close, pass, prices]

/-- The lower endpoint preserves zero and successful fit tests. The
    upper endpoint preserves positivity and refusal, and prices work. -/
private def Facts.outerScope (f : Facts (k+1)) (lo hi : Operand k) : Facts k :=
  ⟨f.zero.map (Operand.close lo), f.positive.map (Operand.close hi),
   f.fits.map (Operand.close lo), f.refused.map (Operand.close hi), f.stable⟩

private theorem subst_mono {w z : Word} (h : w.val ≤ z.val) (op : Operand (k+1)) :
    (op.read (extend w xs)).val ≤ (op.read (extend z xs)).val := by
  cases op with
  | lit => exact Nat.le_refl _
  | param i => cases i using Fin.cases <;> simp [extend, Operand.read, h, atExtended]

private theorem subst_prices (a : Operand k) :
    (prices a).map (Operand.read xs) = extend (a.read xs) xs := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map, prices, extend, Vector.getElem_ofFn]
  generalize (⟨i,hi⟩ : Fin (k+1)) = j
  cases j using Fin.cases <;> simp [Operand.read]

private theorem Facts.Holds.outerScope {w : Word} {f : Facts (k+1)} {a b : Nat}
    (h : f.Holds (extend w xs) a b) {lo hi : Operand k}
    (low : (lo.read xs).val ≤ w.val) (high : w.val ≤ (hi.read xs).val) :
    (f.outerScope lo hi).Holds xs a b := by
  obtain ⟨zero, pos, fits, refused, stable⟩ := h
  refine ⟨?_, ?_, ?_, ?_, stable⟩
  all_goals
    intro j hj
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hj
    rw [Operand.close_eq, Operand.read_pass, subst_prices]
  · have := subst_mono (xs := xs) low i
    have := zero i hi'
    omega
  · exact Nat.lt_of_lt_of_le (pos i hi') (subst_mono high i)
  · exact Nat.le_trans (subst_mono low i) (fits i hi')
  · exact Nat.lt_of_lt_of_le (refused i hi') (subst_mono high i)

private def localContext (lo hi : Operand k) (ctx : Context) : Context
  | 0 => ⟨(lo.range ctx).lower, (hi.range ctx).upper⟩
  | i+1 => ctx i

private theorem local_valid {w : Word} {lo hi : Operand k}
    (low : (lo.read xs).val ≤ w.val) (high : w.val ≤ (hi.read xs).val)
    {ctx : Context} {v : Valuation} (valid : Context.Valid ctx v xs) :
    Context.Valid (localContext lo hi ctx) v (extend w xs) := by
  intro i
  simp only [extend, Vector.getElem_ofFn, Fin.eta]
  cases i using Fin.cases with
  | zero => exact ⟨Nat.le_trans (lo.range_valid valid).1 low, Nat.le_trans high (hi.range_valid valid).2⟩
  | succ j => simpa [localContext] using valid j

def Flow.closeWord (hi : Operand k) (flow : Flow (k+1)) (lo : Operand k := zeroOperand) : Flow k :=
  ⟨flow.edges.map fun (p,e) =>
    (p.rebind (localContext lo hi), { e.pass (prices hi) with facts := e.facts.outerScope lo hi })⟩

private theorem Flow.Covers.closeWord {x : A} {s : Nat} {r : Receipt x B s}
    {flow : Flow (k+1)} {lo hi : Operand k} {w : Word}
    (h : flow.Covers (extend w xs) r)
    (low : (lo.read xs).val ≤ w.val) (high : w.val ≤ (hi.read xs).val) :
    (flow.closeWord hi lo).Covers xs r := by
  obtain ⟨p, e, mem, path, he, facts⟩ := h
  exact ⟨p.rebind (localContext lo hi), { e.pass (prices hi) with facts := e.facts.outerScope lo hi },
    List.mem_map.mpr ⟨_, mem, rfl⟩, path.rebind (local_valid low high),
    (he.monoWords (extend_le high)).pass, facts.outerScope low high⟩

def localRates (rate : Form k) : Rates (k+1) k :=
  atExtended rate fun i => .operand (.param i)

theorem localRates_cover {w : Word} {rate : Form k} (h : w.val ≤ rate.eval 0 xs) :
    (localRates rate).Covers xs (extend w xs) := by
  intro i
  simp only [extend, localRates, Vector.getElem_ofFn, Fin.eta]
  cases i using Fin.cases with
  | zero => exact h
  | succ i => simp [Operand.read]

/-- Use the operand interval for path facts and the independently
    certified affine expression for all four quantitative effects. -/
def Flow.closePrice (flow : Flow (k+1)) (lo hi : Operand k) (rate : Form k) : Flow k :=
  ⟨flow.edges.map fun (p,e) =>
    (p.rebind (localContext lo hi), e.price (localRates rate) (e.facts.outerScope lo hi))⟩

theorem Flow.Covers.closePrice {x : A} {s : Nat} {r : Receipt x B s}
    {flow : Flow (k+1)} {lo hi : Operand k} {rate : Form k} {w : Word}
    (h : flow.Covers (extend w xs) r)
    (low : (lo.read xs).val ≤ w.val) (high : w.val ≤ (hi.read xs).val)
    (price : w.val ≤ rate.eval 0 xs) : (flow.closePrice lo hi rate).Covers xs r := by
  obtain ⟨p, e, mem, path, he, facts⟩ := h
  exact ⟨p.rebind (localContext lo hi), e.price (localRates rate) (e.facts.outerScope lo hi),
    List.mem_map.mpr ⟨_, mem, rfl⟩, path.rebind (local_valid low high),
    he.price (localRates_cover price) _, facts.outerScope low high⟩

def Code.wordLimit : Operand k := .lit ⟨radix - 1, by decide⟩

theorem Code.withinLimit (w : Word) (env : Vector Word k) :
    w.val ≤ (wordLimit.read env).val :=
  Nat.le_sub_one_of_lt w.isLt

/-- Read the owner once, then run the body with the result at parameter
    zero. Like the other immutable arguments it occupies no owned cells.
    Prices use the cap. Runtime control flow uses the exact value. -/
def Code.bindRange {a b : Port} (read : Vector Word k → a.El → Word) (cap : Operand k)
    (bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val) (cost : Nat)
    (body : Body (k+1) a b) (lo : Operand k)
    (low : ∀ xs x, (lo.read xs).val ≤ (read xs x).val) : Body k a b :=
  charge 0 ⟨body.flow.closeWord cap lo, fun args x s gate => do
    let ⟨r, h⟩ ← body.run (extend (read args x) args) x s gate
    return ⟨r, h.closeWord (low args x) (bound args x)⟩⟩ cost

def Code.bindWord {a b : Port} (read : Vector Word k → a.El → Word) (cap : Operand k)
    (bound : ∀ xs x, (read xs x).val ≤ (cap.read xs).val) (cost : Nat)
    (body : Body (k+1) a b) : Body k a b :=
  bindRange read cap bound cost body zeroOperand (fun _ _ => Nat.zero_le _)

/-- Reserve the full price before reading the owner and keep it reserved
    throughout the continuation. Only settlement recovers the savings. -/
def Code.bindTimed {a b : Port} (cost : Nat) (read : Vector Word k → a.El → Timed Word cost)
    (body : Body (k+1) a b) : Body k a b :=
  ⟨(body.flow.closeWord wordLimit).charge 0 cost, fun args x s gate => do
    gate cost
    let value := read args x
    let ⟨r, h⟩ ← body.run (extend value.val args) x s (fun n => gate (cost + n))
    let receipt := { r.charge 0 cost with
      extra := cost - value.spent + r.extra
      bounded := Nat.add_le_add (Nat.sub_le ..) r.bounded }
    return ⟨receipt, (h.closeWord (lo := zeroOperand) (Nat.zero_le _)
      (withinLimit value.val args)).charge 0 cost⟩⟩

/-- The test tags the unchanged owner so ordinary branch composition
    can match each arm with its own fact about the operand. -/
def Code.testZero (op : Operand k) : Code k A (A ⊕ A) :=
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

end V.Linear
