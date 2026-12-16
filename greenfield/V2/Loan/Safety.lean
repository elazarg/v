import V2.Loan.Program
import V2.Trace

/-!
# Address safety of compiled loans

The observer is a specification over the actual core execution. It reports
a fault if any explicit access, focused visit, writeback, prefix loan or
partition probe goes outside the corresponding initialized range. A valid
loan function carries the certificate for this proof by construction.
-/

namespace V2.Loan
open Scalar

variable {len : Nat}

private def unsafeAction (s : State len) : Action → Bool
  | .load _ src i => decide (s.idx i ≥ s.size src)
  | .store i _ => decide (s.idx i ≥ s.span)
  | .swap i j => decide (s.idx i ≥ s.span ∨ s.idx j ≥ s.span)
  | _ => false

private def unsafeVisit (s : State len) (l : Loop) (result : Sum (State len) (State len)) : Bool :=
  match l.mode, result with
  | .each .., .inl _ => decide (s.cursor.pos ≥ s.size l.src)
  | _, _ => false

private def unsafeAdvance (s : State len) (l : Loop) : Bool :=
  match l.src, l.mode with
  | .target, .each .. => decide (s.cursor.pos ≥ s.span)
  | _, _ => false

private def unsafeProbe (s : State len) (q : Query) (w : Window) : Bool :=
  decide (w.lo < w.hi ∧ (w.lo + w.hi)/2 ≥ s.size q.src)

private def unsafeCall (s : State len) (c : Call) : Bool :=
  c.finish.any fun i => decide (s.idx i ≥ s.span)

private def fault (s : State len) (bad : Bool) : Option Unit :=
  if s.span > len ∨ bad = true then some () else none

def badAccess : Observer (Op len) Unit
  | _, _, .act a, s, _, _ => fault s (unsafeAction s a)
  | _, _, .visit l, s, _, r => fault s (unsafeVisit s l r.1)
  | _, _, .advance l, s, _, _ => fault s (unsafeAdvance s l)
  | _, _, .probe q, (s,w), _, _ => fault s (unsafeProbe s q w)
  | _, _, .enter c, s, _, _ => fault s (unsafeCall s c)
  | _, _, _, _, _, _ => none

private abbrev Frame := Cursor → Nat → Prop

/-- The last conjunct lets a nested loop retain an obligation to restore
a valid writeback cursor in its caller. -/
private structure Good (g : Bounds) (C : Frame) (s : State len) : Prop where
  span : s.span ≤ len
  ranges : ∀ b ∈ g, (s.env b.name).toNat < s.size b.src / b.width
  frame : C s.cursor s.span

variable {C D : Frame} {g : Bounds} {s : State len}

private theorem Good.reframe (ok : Good g C s) (h : D s.cursor s.span) : Good g D s :=
  ⟨ok.span, ok.ranges, h⟩

private theorem Good.put (ok : Good g C s) {x : String} (h : free g x = true) (v : Word) :
    Good g C (s.put x v) := by
  refine ⟨ok.span, fun b hb => ?_, ok.frame⟩
  have ne : x ≠ b.name := Ne.symm (by simpa using List.all_eq_true.mp h b hb)
  have eq : (s.put x v).env b.name = s.env b.name := by
    simp [State.env, State.put, Std.HashMap.getD_insert, ne]
  rw [eq]
  exact ok.ranges b hb

private theorem Good.bind (ok : Good g C s) {x : String} (h : free g x = true)
    {src : Input} {width : Nat} {v : Word} (valid : v.toNat < s.size src / width) :
    Good (⟨x,src,width⟩ :: g) C (s.put x v) := by
  refine ⟨ok.span, fun b hb => ?_, ok.frame⟩
  rcases List.mem_cons.mp hb with rfl | mem
  · have eq : (s.put x v).env x = v := by simp [State.env, State.put]
    rw [eq]
    exact valid
  · exact (ok.put h v).ranges b mem

private theorem Good.write (ok : Good g C s) (i : Nat) (x : Word) :
    Good g C (s.write i x) := by
  unfold State.write
  split <;> exact ⟨ok.span, ok.ranges, ok.frame⟩

private theorem Good.idx (ok : Good g C s) {src : Input} {i : Index}
    (allowed : i.valid g src = true) : s.idx i < s.size src := by
  cases i with
  | zero =>
    obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp allowed
    have h := Nat.lt_of_lt_of_le (ok.ranges b hb) (Nat.div_le_self ..)
    rw [← eq_of_beq eq]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) h
  | checked x =>
    obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp allowed
    simp only [Bool.and_eq_true, beq_iff_eq] at eq
    rw [← eq.1, ← eq.2]
    exact Nat.lt_of_lt_of_le (ok.ranges b hb) (Nat.div_le_self ..)
  | derived a x pos =>
    simp only [Index.valid, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at allowed
    rw [allowed.1]
    exact s.derived_lt src x pos (ok.ranges _ allowed.2)

private theorem Good.act (ok : Good g C s) (a : Action) (allowed : a.valid g = true) :
    unsafeAction s a = false ∧ Good g C (s.act a) := by
  cases a with
  | assign => exact ⟨rfl, ok.put allowed _⟩
  | load x src i =>
    obtain ⟨fr, valid⟩ := Bool.and_eq_true_iff.mp allowed
    exact ⟨decide_eq_false (Nat.not_le.mpr (ok.idx valid)), ok.put fr _⟩
  | store i _ =>
    have h : s.idx i < s.span := ok.idx (src := .target) (i := i) allowed
    exact ⟨decide_eq_false (Nat.not_le.mpr h), ok.write _ _⟩
  | swap i j =>
    obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp allowed
    have h : s.idx i < s.span := ok.idx first
    have k : s.idx j < s.span := ok.idx second
    exact ⟨decide_eq_false (by omega), (ok.write _ _).write _ _⟩
  | _ => exact ⟨rfl, ok.span, ok.ranges, ok.frame⟩

/-- Safety is stated directly on the trace of the compiled code. -/
private def Safe {α β : Type} (p : Prog (Op len) α β) (P : α → Prop) (Q : β → Prop) : Prop :=
  ∀ a k, P a → p.history sem badAccess a k = [] ∧ Q (p.run sem a k).1

namespace Safe

variable {α β γ δ : Type} {P : α → Prop} {Q : β → Prop} {R : γ → Prop}

private theorem skip : Safe (len := len) .skip P P := fun _ _ h => ⟨rfl,h⟩

private theorem prim {op : Op len α β}
    (h : ∀ a k, P a → badAccess op a k (sem op a k) = none ∧ Q (sem op a k).1) :
    Safe (.prim op) P Q := by
  intro a k ha
  obtain ⟨none, out⟩ := h a k ha
  exact ⟨by rw [Prog.history, none]; rfl, out⟩

private theorem seq {a : Prog (Op len) α β} {b : Prog (Op len) β γ}
    (h : Safe a P Q) (j : Safe b Q R) : Safe (.seq a b) P R := by
  intro x k hx
  obtain ⟨e,y⟩ := h x k hx
  obtain ⟨f,z⟩ := j _ ((a.run sem x k).2.cells.remaining k) y
  exact ⟨by simp only [Prog.history, e, f, List.nil_append], z⟩

private theorem branch {a : Prog (Op len) α γ} {b : Prog (Op len) β γ}
    (h : Safe a P R) (j : Safe b Q R) : Safe (.branch a b) (Sum.elim P Q) R := by
  rintro (x|y) k ok
  · exact h x k ok
  · exact j y k ok

private theorem loop {a : Prog (Op len) α α} (h : Safe a P P) (n : Nat) :
    Safe (.loop n a) P P := by
  intro x k hx
  simp only [Prog.run, Prog.history]
  induction n generalizing x k with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
    obtain ⟨e,y⟩ := h x k hx
    obtain ⟨f,z⟩ := ih _ ((a.run sem x k).2.cells.remaining k) y
    exact ⟨by simp only [Prog.historyLoop, e, f, List.nil_append], z⟩

private theorem first {a : Prog (Op len) α β} {P : α × δ → Prop} {Q : β × δ → Prop}
    (h : ∀ d, Safe a (fun x => P (x,d)) (fun x => Q (x,d))) : Safe (.first a) P Q := by
  rintro ⟨x,d⟩ k ok
  exact h d x k ok

private theorem active :
    Safe (.prim (.active (len := len))) (Good g C) (Sum.elim (Good g C) (Good g C)) := by
  apply prim
  intro s _ ok
  refine ⟨rfl,?_⟩
  simp only [sem]
  split <;> exact ok

private theorem test (t : Test) (h : t.allowed g = true) :
    Safe (.prim (.test (len := len) t)) (Good g C)
      (Sum.elim (Good (t.bindings g) C) (Good g C)) := by
  apply prim
  intro s _ ok
  refine ⟨rfl,?_⟩
  cases t with
  | word e => simp only [sem, State.test]; split <;> exact ok
  | index x e src edge =>
    simp only [sem, State.test, Test.bindings]
    split
    · rename_i valid
      exact ok.bind h (by simpa using (Bool.and_eq_true_iff.mp valid).1)
    · exact ok

private theorem act (a : Action) (h : a.valid g = true) :
    Safe (.prim (.act (len := len) a)) (Good g C) (Good g C) := by
  apply prim
  intro s _ ok
  obtain ⟨access, good⟩ := ok.act a h
  exact ⟨by simp [badAccess, access, fault, ok.span], good⟩

private def focused (l : Loop) (C : Frame) : Frame :=
  fun c n => C c n ∧ (l.src = .target → (∃ x b cap, l.mode = .each x b cap) → c.pos < n)

private theorem visit (l : Loop) (h : l.allowed g = true) :
    Safe (.prim (.visit (len := len) l)) (Good g C)
      (Sum.elim (Good (l.bindings g) (focused l C)) (Good g C)) := by
  apply prim
  intro s _ ok
  constructor
  · simp only [badAccess, sem, State.visit]
    split
    · cases hm : l.mode <;> simp [fault, unsafeVisit, hm, ok.span]
    · cases hm : l.mode <;> simp [fault, unsafeVisit, hm, ok.span]
      by_cases hpos : s.cursor.pos < s.size l.src <;> simp [hpos]
  cases hm : l.mode <;> simp only [Loop.allowed, hm] at h
    <;> simp only [sem, State.visit, Loop.bindings, hm]
    <;> split
    <;> try exact ok
  all_goals try exact ok.reframe ⟨ok.frame, by simp [hm]⟩
  all_goals split
  all_goals try exact ok
  case each.isFalse.isTrue x b cap _ pos =>
    refine (ok.put h _).reframe ⟨ok.frame, ?_⟩
    intro target _
    rw [target] at pos
    exact pos
  all_goals
    rename_i _ pos
    refine (ok.bind h ?_).reframe ⟨ok.frame, by simp [hm]⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pos.2]
    try rw [Nat.div_one]
    exact pos.1

private theorem advance (l : Loop) (I : Nat → Prop) :
    Safe (.prim (.advance (len := len) l)) (Good (l.bindings g) (focused l (fun _ n => I n)))
      (Good g (fun _ n => I n)) := by
  apply prim
  intro s _ ok
  constructor
  · cases hs : l.src <;> cases hm : l.mode <;> simp [badAccess, unsafeAdvance, hs, hm, fault, ok.span]
    exact ok.frame.2 hs ⟨_,_,_,hm⟩
  have base : Good g (fun _ n => I n) s := by
    refine ⟨ok.span, fun b hb => ok.ranges b ?_, ok.frame.1⟩
    cases hm : l.mode <;> simp [Loop.bindings, hm, hb]
  cases hs : l.src <;> cases hm : l.mode <;> simp only [sem, State.advance, hs, hm]
  all_goals try (split <;> exact ⟨base.span,base.ranges,base.frame⟩)
  rename_i x _ _
  have w := base.write s.cursor.pos (s.env x)
  split <;> exact ⟨w.span,w.ranges,w.frame⟩

private def savedCursor (g : Bounds) (C : Frame) (x : State len × Cursor) : Prop :=
  Good g (fun _ => C x.2) x.1

private theorem startLoop (l : Loop) :
    Safe (.prim (.startLoop (len := len) l)) (Good g C) (savedCursor g C) :=
  prim fun _ _ ok => ⟨rfl, ok.span, ok.ranges, ok.frame⟩

private theorem endLoop :
    Safe (.prim (.endLoop (len := len))) (savedCursor g C) (Good g C) :=
  prim fun ⟨_,_⟩ _ ok => ⟨rfl, ok.span, ok.ranges, ok.frame⟩

private def inSearch (g : Bounds) (C : Frame) (q : Query) (x : State len × Window) : Prop :=
  Good g C x.1 ∧ x.2.hi ≤ x.1.size q.src

private theorem beginSearch (q : Query) :
    Safe (.prim (.beginSearch (len := len) q)) (Good g C) (inSearch g C q) :=
  prim fun _ _ ok => ⟨rfl, ok, Nat.le_refl _⟩

private theorem probe (q : Query) :
    Safe (.prim (.probe (len := len) q)) (inSearch g C q) (inSearch g C q) := by
  apply prim
  rintro ⟨s,w⟩ _ ⟨good,hi⟩
  change w.hi ≤ s.size q.src at hi
  constructor
  · simp [badAccess, fault, unsafeProbe, good.span]
    omega
  refine ⟨good, ?_⟩
  simp only [sem, Window.step]
  split
  · split <;> simp only <;> omega
  · exact hi

private theorem finishSearch (q : Query) (h : free g q.result = true) :
    Safe (.prim (.finishSearch (len := len) q)) (inSearch g C q) (Good g C) :=
  prim fun ⟨_,_⟩ _ ok => ⟨rfl, ok.1.put h _⟩

private def inner (s : State len) := Good [] (fun _ _ => True) s

private def savedScope (g : Bounds) (C : Frame) (x : State len × Scope) : Prop :=
  Good g C (⟨x.2,x.1.data⟩ : State len) ∧ inner x.1

private theorem enter (c : Call) (h : c.allowed g = true) :
    Safe (.prim (.enter (len := len) c)) (Good g C) (savedScope g C) := by
  apply prim
  intro s _ ok
  constructor
  · cases e : c.finish with
    | none => simp [badAccess, unsafeCall, fault, e, ok.span]
    | some i =>
      have hi := (Option.all_eq_true ..).mp (Bool.and_eq_true_iff.mp h).1 i e
      have lt : s.idx i < s.span := ok.idx hi
      simp [badAccess, unsafeCall, fault, e, lt, ok.span]
  · exact ⟨ok, Nat.le_trans (Nat.min_le_right ..) ok.span, (fun _ bad => by cases bad), trivial⟩

private theorem leave (c : Call) (h : c.allowed g = true) :
    Safe (.prim (.leave (len := len) c.result)) (savedScope g C) (Good g C) := by
  apply prim
  rintro ⟨s,outer⟩ _ ⟨ok,_⟩
  refine ⟨rfl, ?_⟩
  cases e : c.result with
  | none => exact ok
  | some x =>
    have fr := (Option.all_eq_true ..).mp (Bool.and_eq_true_iff.mp h).2 x e
    exact ok.put fr _

private theorem call {p : Block.Program len} (h : Safe p inner inner) :
    Safe (.first p) (savedScope g C) (savedScope g C) := by
  rintro ⟨s,outer⟩ k ⟨ok,good⟩
  obtain ⟨e,out⟩ := h s k good
  exact ⟨e,⟨ok.span,ok.ranges,ok.frame⟩,out⟩

private theorem release (t : Test) {p : Block.Program len}
    (h : Safe p (Good (t.bindings g) C) (Good (t.bindings g) C)) :
    Safe p (Good (t.bindings g) C) (Good g C) := by
  intro s k ok
  obtain ⟨e,out⟩ := h s k ok
  refine ⟨e, out.span, fun b hb => out.ranges b ?_, out.frame⟩
  cases t <;> simp [Test.bindings, hb]

private theorem compiled (b : Block) (n : Nat) (h : b.indexOK g = true) :
    Safe (b.compile len n) (Good g C) (Good g C) := by
  induction b generalizing g C with
  | skip => exact skip
  | act a => exact act a h
  | seq a b ha hb =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp h
    exact seq (ha first) (seq active (branch (hb last) skip))
  | branch t a b ha hb =>
    simp only [Block.indexOK, Bool.and_eq_true] at h
    exact seq (test t h.1.1) (branch (release t (ha h.1.2)) (hb h.2))
  | loop l b ih =>
    obtain ⟨fr,valid⟩ := Bool.and_eq_true_iff.mp h
    refine seq (startLoop l) (seq (first ?_) endLoop)
    intro cur
    exact loop (seq (visit l fr) (branch (seq (ih valid) (advance l (C cur))) skip)) _
  | partition q =>
    exact seq (beginSearch q) (seq (loop (probe q) _) (finishSearch q h))
  | inlineCall c b ih =>
    obtain ⟨valid,check⟩ := Bool.and_eq_true_iff.mp h
    exact seq (enter c valid) (seq (call (ih check)) (leave c valid))

end Safe

/-- Every access in the execution of a checked block is in bounds, for
every initial machine state with a valid visible prefix. -/
theorem Block.index_safe (b : Block) (checked : b.indexOK [] = true)
    (s : State len) (ok : s.span ≤ len) (n space : Nat) :
    (b.compile len n).history sem badAccess s space = [] :=
  (Safe.compiled (C := fun _ _ => True) b n checked s space
    ⟨ok,(fun _ h => by cases h),trivial⟩).1

/-- The exact core program and initial state used in `Func.execute`
produce no out-of-bounds access event. No input precondition is needed. -/
theorem Func.index_safe (f : Func) (buf readers args) :
    (f.body.compile buf.length (limit buf readers)).history sem badAccess
      (f.initial buf readers args) 0 = [] :=
  f.body.index_safe f.checked _ (Nat.le_refl _) _ _

end V2.Loan
