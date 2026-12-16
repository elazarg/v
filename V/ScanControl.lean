import V.RelinkScan
import V.ArrayChecker

namespace V.Relink
open Borrow Indexed

variable {k d : Nat} {room r : Bool}

/-- Data equivalence is compositional even when paths have different
    charges. Check the joined polynomial once at the outer boundary. -/
structure Same (a b : Tail k room r) : Prop where
  depth : b.depth = a.depth
  same : ∀ buf args slot,
    let x := a.run buf args slot
    let y := b.run buf args slot
    x.result = y.result ∧ x.after = y.after ∧ x.peak.val = y.peak.val

namespace Same

theorem refl (t : Tail k room r) : Same t t :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

variable {a b : Tail k room r}

theorem branch {u v : Tail k room r} (yes : Same a b) (no : Same u v)
    (test : Condition (Vector Word k)) : Same (.branch test a u) (.branch test b v) := by
  refine ⟨by change max b.depth v.depth = max a.depth u.depth; rw [yes.depth, no.depth], fun buf args slot => ?_⟩
  dsimp only [Tail.branch]
  split
  · exact yes.same buf args slot
  · exact no.same buf args slot

theorem guardEq (h : Same a b) (i : Fin k) (w : Word) (ret : Exit (Vector Word k) r) :
    Same (.guardEq i w ret a) (.guardEq i w ret b) := by
  refine ⟨h.depth, fun buf args slot => ?_⟩
  dsimp only [Tail.guardEq, Tail.guardReturn]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact h.same buf args slot

theorem push {u v : Tail k false r} (h : Same u v) {cost : Nat}
    (value : Vector Word k → Timed Word cost) : Same (.push value u) (.push value v) := by
  refine ⟨h.depth, fun buf args slot => ?_⟩
  exact h.same ⟨buf.data.push (value args).val, buf.capacity,
    by rw [Array.size_push]; exact slot rfl⟩ args (by simp)

theorem assign (h : Same a b) {cost : Nat} (edit : Vector Word k → Timed (Vector Word k) cost) :
    Same (.assignTimed edit a) (.assignTimed edit b) :=
  ⟨h.depth, fun buf args slot => h.same buf (edit args).val slot⟩

theorem call (h : Same a b) (c : Tail.FixedCall k) :
    Same (c.before a) (c.before b) := by
  refine ⟨congrArg (max c.depth) h.depth, fun buf args slot => ?_⟩
  let u := c.run buf args
  obtain ⟨er, ea, ep⟩ := h.same u.after u.vars (by rw [u.length, u.capacity]; exact slot)
  exact ⟨er, ea, congrArg (max u.peak.val) ep⟩

theorem pass (h : Same a b) (price : Cost) (depth : Nat)
    (scan : {n : Nat} → Nat → State k n → Pass k n depth)
    (paid : ∀ {n : Nat} (extra : Nat) (s : State k n), (scan extra s).work ≤ price.eval n) :
    Same (.withIndexedPass price depth scan paid a) (.withIndexedPass price depth scan paid b) := by
  refine ⟨congrArg (max depth) h.depth, fun buf args slot => ?_⟩
  let u := scan (buf.capacity - buf.data.size) ⟨buf.data.toVector, args⟩
  let mid : Buffer := ⟨u.state.data.toArray, buf.capacity, by simpa using buf.fits⟩
  obtain ⟨er, ea, ep⟩ := h.same mid u.state.vars (by simpa [mid] using slot)
  exact ⟨er, ea, congrArg (max u.peak.val) ep⟩

private theorem finish (h : Same a b) (m : Nat) (mid : Buffer) (vars : Vector Word k)
      (allow : room = true → mid.data.size < mid.capacity) :
      let x := a.run mid vars allow
      let y := b.run mid vars allow
      x.result = y.result ∧ x.after = y.after ∧ max m x.peak.val = max m y.peak.val := by
  obtain ⟨er, ea, ep⟩ := h.same mid vars allow
  exact ⟨er, ea, congrArg (max m) ep⟩

theorem prefixes (h : Same a b) (edit : Block k 1) (callee : Tail 0 false false) (dispatch : Nat) :
    Same (.prefixes edit callee dispatch a) (.prefixes edit callee dispatch b) := by
  refine ⟨congrArg (max (dispatch + callee.depth)) h.depth, fun buf args slot => ?_⟩
  apply h.finish

private theorem element (h : Same a b) (buf : Buffer)
    (slot : room = true → buf.data.size < buf.capacity) (p : Body.Pass k buf.data.size r)
    (i j : Nat)
    (x : p.work ≤ i ∧ (p.returned = none → p.work + a.bound.eval buf.data.size ≤ i))
    (y : p.work ≤ j ∧ (p.returned = none → p.work + b.bound.eval buf.data.size ≤ j)) :
    let u := (a.resume buf slot p i x).val
    let v := (b.resume buf slot p j y).val
    u.result = v.result ∧ u.after = v.after ∧ u.peak.val = v.peak.val := by
  dsimp only [Tail.resume]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact h.same ⟨p.data.toArray, buf.capacity, by simpa using buf.fits⟩ p.args (by simpa using slot)

theorem each (h : Same a b) (body : Body k r) (reverse : Bool) :
    Same (.each body a reverse) (.each body b reverse) := by
  refine ⟨h.depth, fun buf args slot => ?_⟩
  exact h.element buf slot _ _ _ (body.scan_cost _ args a.bound reverse)
    (body.scan_cost _ args b.bound reverse)

theorem limited (h : Same a b) (body : Body k r) (reverse : Bool) (limit : Linear.Operand k) :
    Same (.limited body a reverse limit) (.limited body b reverse limit) := by
  refine ⟨h.depth, fun buf args slot => ?_⟩
  apply h.element

private def resume (t : Tail k room r) (buf : Buffer)
    (slot : room = true → buf.data.size < buf.capacity) (s : State k buf.data.size) :=
  let mid : Buffer := ⟨s.data.toArray, buf.capacity, by simpa using buf.fits⟩
  let o := t.run mid s.vars (by simpa [mid] using slot)
  (o.result, o.after, max 0 o.peak.val)

theorem indexed (h : Same a b) (pos : 0 < d)
    {x y : Block k d} (loop : Actions x y) :
    Same (.indexed x pos a) (.indexed y pos b) := by
  constructor
  · change max 0 b.depth = max 0 a.depth
    rw [h.depth]
  · intro buf args slot
    let start : State k buf.data.size := ⟨buf.data.toVector, args⟩
    let finish := (y.scan start).1
    let mid : Buffer := ⟨finish.data.toArray, buf.capacity, by simpa using buf.fits⟩
    have haveSlot : room = true → mid.data.size < mid.capacity := by
      simpa [mid] using slot
    obtain ⟨er, ea, ep⟩ := h.same mid finish.vars haveSlot
    have eq : resume a buf slot (x.scan start).1 = resume b buf slot (y.scan start).1 := by
      rw [loop.scan]
      exact Prod.ext er (Prod.ext ea (congrArg (max 0) ep))
    exact ⟨congrArg Prod.fst eq, congrArg (·.2.1) eq, congrArg (·.2.2) eq⟩

end Same

/-- A continuation need not compile on its own. A returning arm does
    not force the fallthrough error at the end of a word-returning tail. -/
def Both (R : α → α → Prop) (l r : Except String α) : Prop :=
  ∀ a b, l = .ok a → r = .ok b → R a b

theorem Both.identical {R : α → α → Prop} (h : ∀ x, R x x) (x : Except String α) :
    Both R x x := by
  intro a b ha hb
  cases Except.ok.inj (ha.symm.trans hb)
  exact h _

theorem Both.bind {R : α → α → Prop} {S : β → β → Prop}
    {x y : Except String α} {f g : α → Except String β} (h : Both R x y)
    (step : ∀ u v, R u v → Both S (f u) (g v)) : Both S (x >>= f) (y >>= g) := by
  intro a b ha hb
  obtain ⟨u, hu, hf⟩ := bind_ok.mp ha
  obtain ⟨v, hv, hg⟩ := bind_ok.mp hb
  exact step u v (h _ _ hu hv) _ _ hf hg

theorem Both.pure {R : α → α → Prop} {x y : α} (h : R x y) :
    Both R (Pure.pure x) (Pure.pure y) := by
  intro a b ha hb
  cases ha; cases hb; exact h

theorem Both.shared {R : β → β → Prop} {x : Except String α}
    {f g : α → Except String β} (step : ∀ u, Both R (f u) (g u)) :
    Both R (x >>= f) (x >>= g) :=
  (Both.identical (R := Eq) (fun _ => rfl) x).bind (by intro u v e; subst v; exact step u)

/-- The other fixed-tail instructions are contexts. Only a counted scan
    or a branch that may contain one needs a separate source rule. -/
def context : ArrayStmt → Bool
  | .indexed .. | .branch .. => false
  | _ => true

private theorem through (rule : LoopRule) (room : Bool) (fs : Table) (f : ArrayFn) (last : Bool)
    (e e' : EditContinuation f.params.length r) (join : ∀ i, Both Same (e i) (e' i))
    (s : ArrayStmt) (ok : context s = true) :
    Both Same (compileStatement rule fs f room r last e s)
      (compileStatement rule fs f room r last e' s) := by
  cases s <;> try contradiction
  all_goals rw [compileStatement, compileStatement]
  all_goals try exact Both.identical Same.refl _
  case push =>
    refine Both.shared ?_; intro _
    refine Both.shared ?_; intro value
    cases room
    · exact Both.identical Same.refl _
    · simp only [dite_true]
      refine (join false).bind ?_; intro _ _ h
      exact Both.pure (h.push value)
  case each item array body rev limit =>
    refine Both.shared ?_; intro _
    refine Both.shared ?_; intro _
    refine Both.shared ?_; intro edit
    refine (join room).bind ?_; intro a b h
    cases limit
    · exact Both.pure (h.each _ _)
    · refine Both.shared ?_; intro l
      exact Both.pure (h.limited edit rev l)
  case set =>
    refine Both.shared ?_; intro _
    refine Both.shared ?_; intro _
    refine (join room).bind ?_; intro a b h
    exact Both.pure (h.assign _)
  case guardEq =>
    refine Both.shared ?_; intro i
    refine Both.shared ?_; intro w
    refine Both.shared ?_; intro out
    refine (join room).bind ?_; intro a b h
    exact Both.pure (h.guardEq i w out)
  case call =>
    refine Both.shared ?_; intro c
    refine (join room).bind ?_; intro a b h
    exact Both.pure (h.call c)
  case prefixes =>
    refine Both.shared ?_; intro _
    refine Both.shared ?_; intro edit
    refine Both.shared ?_; intro callee
    refine (join room).bind ?_; intro a b h
    exact Both.pure (h.prefixes edit callee _)
  case partition =>
    refine Both.shared ?_; intro _
    refine Both.shared ?_; intro _
    refine Both.shared ?_; intro _
    refine Both.shared ?_; intro _
    refine (join room).bind ?_; intro a b h
    refine Both.pure ⟨?_, fun buf args slot => ?_⟩
    · exact congrArg (max 0) h.depth
    · apply h.finish
  case ascend | descend =>
    refine Both.shared ?_; intro _
    refine Both.shared ?_; intro _
    refine (join room).bind ?_; intro a b h
    refine Both.pure ⟨?_, fun buf args slot => ?_⟩
    · exact congrArg (max 0) h.depth
    · apply h.finish
  case bounded | atIndex =>
    refine Both.shared ?_; intro _
    refine (join room).bind ?_; intro a b h
    refine Both.pure ?_; apply h.pass

/-- Every counted scan is tied to ordinary name resolution and both
    production compiler runs. No unchecked suffix can hide a later scan. -/
inductive Rebound (env : WordEnv) (f : ArrayFn) :
    List ArrayStmt → List ArrayStmt → Nat → Prop
  | done : Rebound env f [] [] 0
  | scan {ops rest rest' count d} {cursor : String} {pos : 0 < d}
      (array : String) (c : Scan env f cursor pos ops)
      (next : Rebound env f rest rest' count) :
      Rebound env f (.indexed cursor array d ops :: rest)
        (.indexed cursor array d c.linked :: rest') (count + 1)
  | branch {yes yes' no no' rest rest' m n count} (test)
      (left : Rebound env f yes yes' m) (right : Rebound env f no no' n)
      (next : Rebound env f rest rest' count) :
      Rebound env f (.branch test yes no :: rest)
        (.branch test yes' no' :: rest') (m + n + count)
  | step {rest rest' count} (s) (ok : context s = true) (next : Rebound env f rest rest' count) :
      Rebound env f (s :: rest) (s :: rest') count

private theorem related (rule : LoopRule) (room : Bool) {env : WordEnv} {f : ArrayFn} {ops linked count}
    (h : Rebound env f ops linked count) (fs : Table)
    (e e' : EditContinuation f.params.length r) (join : ∀ i, Both Same (e i) (e' i)) :
    Both Same (compileBlockTail rule fs f room r e ops)
      (compileBlockTail rule fs f room r e' linked) := by
  induction h generalizing room e e' with
  | done => exact join room
  | step s ok next ih =>
    have last := show ∀ {a b n}, Rebound env f a b n → a.isEmpty = b.isEmpty by
      intro a b n eq; cases eq <;> rfl
    rw [compileBlockTail, compileBlockTail, last next]
    refine through rule room _ _ _ _ _ ?_ s ok
    exact fun i => ih i e e' join
  | @scan _ _ _ _ d cursor pos array c _ ih =>
    rw [compileBlockTail, compileBlockTail, compileStatement, compileStatement]
    refine Both.shared ?_; intro _
    simp only [dite_eq_left pos, c.original, c.candidate]
    refine Both.bind (R := Actions) ?_ ?_
    · exact Both.pure c.valid
    · intro x y h
      refine (ih room e e' join).bind ?_
      intro a b next
      exact Both.pure (next.indexed pos h)
  | branch test _ _ _ left right ih =>
    rw [compileBlockTail, compileBlockTail, compileStatement, compileStatement]
    refine Both.bind (R := fun _ _ => True) ?_ ?_
    · exact fun _ _ _ _ => trivial
    intro _ _ _
    refine Both.shared ?_; intro condition
    have rest := fun i => ih i e e' join
    refine Both.bind (R := Same) ?_ ?_
    · refine left room _ _ ?_
      intro i
      cases i
      · exact rest false
      · cases room
        · exact Both.identical Same.refl _
        · exact rest true
    intro a b yes
    refine Both.bind (R := Same) ?_ ?_
    · refine right room _ _ ?_
      intro i
      cases i
      · exact rest false
      · cases room
        · exact Both.identical Same.refl _
        · exact rest true
    intro c d no
    exact Both.pure (yes.branch no condition)

theorem Rebound.sound {rule : LoopRule} {env : WordEnv} {f : ArrayFn} {ops linked count}
    (h : Rebound env f ops linked count) {fs : Table} {a b : Tail f.params.length room r}
    (ha : compileTail rule fs f room r ops = .ok a)
    (hb : compileTail rule fs f room r linked = .ok b) : Same a b :=
  related rule room h fs (fun _ => fallthrough r) (fun _ => fallthrough r)
    (fun _ => Both.identical Same.refl _) a b ha hb

end V.Relink
