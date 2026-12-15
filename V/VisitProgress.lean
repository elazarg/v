import V.IndexGuard
import V.IndexCall

namespace V.Borrow.Indexed

variable {k n : Nat} {cursor : Fin k} {stride : Nat} {m : List Domain} {d : Domain}

/-- Every decision costs at least one. Consequently a zero price for a
    kind of exit rules that exit out, even across a shared continuation. -/
def Progress.Post (cursor : Fin k) (stride idle last : Nat) (advances needsRoom needsRange : Bool)
    (size : Nat) (start : Word) (out : Decision k n Unit) : Prop :=
  0 < out.work ∧
  if out.next.isSome then
    (out.state.vars[cursor] = start ∧ out.work ≤ idle) ∨
    (advances = true ∧ out.state.vars[cursor].val = (start.val + stride) % radix ∧
      (needsRange = false → start.val + stride < radix) ∧
      (needsRoom = false → start.val + stride < radix → start.val + stride ≤ size))
  else out.work ≤ last

/-- A visit with separate prices for staying put and breaking. A visit
    that advances uses the underlying path price. Pending bounds on
    advancement can be discharged by enclosing tests and probes. -/
structure Progress (cursor : Fin k) (stride : Nat) (m : List Domain) where
  path : Path bounded k m Nat
  idle : Nat
  last : Nat
  advances : Bool
  needsRoom : Bool
  needsRange : Bool
  sound : ∀ {n : Nat} (ctx : Scope bounded m n) (s : State k n),
    Progress.Post cursor stride idle last advances needsRoom needsRange
      (extent n ctx.base) s.vars[cursor] (path.run ctx s).val

namespace Progress

private def addCost (c bound : Nat) := if bound = 0 then 0 else c + bound

private theorem paid {w a b spent c : Nat} (hc : spent ≤ c) (pos : 0 < w) (small : w ≤ a) (le : a ≤ b) :
    spent + w ≤ addCost c b := by
  unfold addCost
  split <;> omega

private theorem Post.lift {i l i' l' size : Nat} {a b r a' b' r' : Bool} {x : Word}
    {out : Decision k n Unit} (h : Post cursor stride i l a b r size x out)
    {spent c : Nat} (hc : spent ≤ c) (hi : i ≤ i') (hl : l ≤ l') (ha : a = true → a' = true)
    (hb : b' = false → b = false ∨ (x.val + stride < radix → x.val + stride ≤ size))
    (hr : r' = false → r = false ∨ x.val + stride < radix) :
    Post cursor stride (addCost c i') (addCost c l') a' b' r' size x
      { out with work := spent + out.work } := by
  obtain ⟨pos, h⟩ := h
  refine ⟨Nat.add_pos_right spent pos, ?_⟩
  simp only
  split at h <;> rename_i hnext <;> simp only [hnext, ↓reduceIte]
  · rcases h with h | ⟨ad, eq, range, room⟩
    · exact .inl ⟨h.1, paid hc pos h.2 hi⟩
    · exact .inr ⟨ha ad, eq, fun e => (hr e).elim range id, fun e => (hb e).elim room id⟩
  · exact paid hc pos h hl

def stop : Progress cursor stride m :=
  ⟨.stop, 0, 1, false, false, false, by intros; exact ⟨Nat.zero_lt_succ _, show 1 ≤ 1 from Nat.le_refl _⟩⟩

def advance : Progress cursor stride m :=
  ⟨.advance fun _ => (), 1, 0, false, false, false,
    by intros; exact ⟨Nat.zero_lt_succ _, show _ ∨ _ from .inl ⟨rfl, Nat.le_refl _⟩⟩⟩

def weaken (tail : Progress cursor stride m) : Progress cursor stride (d :: m) :=
  ⟨tail.path.weaken, tail.idle, tail.last, tail.advances, tail.needsRoom, tail.needsRange,
    fun ctx s => tail.sound ⟨ctx.base, fun i => ctx.bindings i.succ, ctx.spare⟩ s⟩

variable (op : Action k (Scope bounded m)) (rest : Progress cursor stride m)

/-- A prefix may change the cursor arbitrarily if every continuation
    breaks. Positive work rules out a continuing visit with zero idle
    allowance and no advancing path. -/
private theorem Post.prepend {i l size : Nat} {a b r : Bool} {x y : Word}
    {out : Decision k n Unit} (h : Post cursor stride i l a b r size y out)
    {spent c : Nat} (hc : spent ≤ c) (safe : y = x ∨ (i = 0 ∧ a = false)) :
    Post cursor stride (addCost c i) (addCost c l) a b r size x
      { out with work := spent + out.work } := by
  rcases safe with rfl | ⟨idle, adv⟩
  · exact h.lift hc (Nat.le_refl _) (Nat.le_refl _) id Or.inl Or.inl
  obtain ⟨pos, h⟩ := h
  refine ⟨Nat.add_pos_right _ pos, ?_⟩
  simp only
  split at h
  · simp [adv, idle] at h
    omega
  · rename_i e
    rw [ite_eq_right e]
    exact paid hc pos h (Nat.le_refl _)

def step (safe : (∀ {n} (ctx : Scope bounded m n) (s : State k n),
    (op.run ctx s).val.vars[cursor] = s.vars[cursor]) ∨
    (rest.idle = 0 ∧ rest.advances = false)) : Progress cursor stride m :=
  ⟨.step op rest.path, addCost op.cost rest.idle, addCost op.cost rest.last,
    rest.advances, rest.needsRoom, rest.needsRange, by
      intro n ctx s
      exact (rest.sound ctx (op.run ctx s).val).prepend (op.run ctx s).paid
        (safe.imp_left fun h => h ctx s)⟩

/-- A fixed helper may change the data. The result slot is the sole
    possible write to the caller's words, even on an early return. -/
def call (c : Tail.FixedCall k) (cap : Nat) (paid : ∀ n, c.bound.eval n ≤ cap)
    (tail : Progress cursor stride m)
    (safe : c.dest.target ≠ some cursor ∨ (tail.idle = 0 ∧ tail.advances = false)) :
    Progress cursor stride m :=
  ⟨.constantCall c cap paid tail.path, addCost cap tail.idle, addCost cap tail.last,
    tail.advances, tail.needsRoom, tail.needsRange, by
      intro n ctx s
      let entry : Scope bounded [] n := ⟨ctx.base, fun i => Fin.elim0 i, ctx.spare⟩
      let sub := (Scan.call c).run entry s
      have charge : sub.work ≤ cap :=
        Nat.le_trans ((Scan.call c).paid entry s) (paid _)
      exact (tail.sound ctx sub.state).prepend charge
        (safe.imp_left fun h => c.dest.preserves _ s.vars cursor h)⟩

def increment (adv : rest.advances = false)
    (h : ∀ {n} (ctx : Scope bounded m n) (s : State k n),
      (op.run ctx s).val.vars[cursor].val = (s.vars[cursor].val + stride) % radix) :
    Progress cursor stride m :=
  ⟨.step op rest.path, 0, addCost op.cost rest.last, true, true, true, by
    intro n ctx s
    obtain ⟨pos, hs⟩ := rest.sound ctx (op.run ctx s).val
    simp only [Post, Path.step, Path.charge]
    refine ⟨by omega, ?_⟩
    split at hs
    · rename_i e
      rw [ite_eq_left e]
      simp [adv] at hs
      exact .inr ⟨trivial, (congrArg Fin.val hs.1).trans (h ctx s), by simp, by simp⟩
    · rename_i e
      rw [ite_eq_right e]
      exact paid (op.run ctx s).paid pos hs (Nat.le_refl _)⟩

private theorem left {a b : Bool} {P : Prop} (h : (a || b) = false) : a = false ∨ P :=
  .inl (Bool.or_eq_false_iff.mp h).1

private theorem right {a b : Bool} {P : Prop} (h : (a || b) = false) : b = false ∨ P :=
  .inl (Bool.or_eq_false_iff.mp h).2

def branch {cost : Nat} (test : Vector Word k → Timed Word cost) (yes no : Progress cursor stride m)
    (range : Option (PLift (∀ vars : Vector Word k,
      (test vars).val.val = 0 → vars[cursor].val + stride < radix)) := none) :
    Progress cursor stride m :=
  ⟨.branch test yes.path no.path,
    addCost (cost + 1) (max yes.idle no.idle), addCost (cost + 1) (max yes.last no.last),
    yes.advances || no.advances, yes.needsRoom || no.needsRoom,
    yes.needsRange || (no.needsRange && range.isNone), by
      intro n ctx s
      simp only [Path.branch]
      split
      · exact (yes.sound ctx s).lift (Nat.succ_le_succ (test s.vars).paid) (Nat.le_max_left ..) (Nat.le_max_left ..)
          (fun e => by simp [e]) left left
      · rename_i e
        refine (no.sound ctx s).lift (Nat.succ_le_succ (test s.vars).paid) (Nat.le_max_right ..) (Nat.le_max_right ..)
          (fun e => by simp [e]) right ?_
        cases range with
        | none => simp only [Option.isNone_none, Bool.and_true]; exact right
        | some proof => exact fun _ => .inr (proof.down _ (by simpa using e))⟩

def probe (candidate : Probe bounded k d) (yes : Progress cursor stride (d :: m))
    (no : Progress cursor stride m)
    (room : Option (PLift (∀ {n : Nat} (base : List Buffer) (vars : Vector Word k),
      (candidate.check (n := n) base vars).val.isSome = true → vars[cursor].val + stride < radix →
        vars[cursor].val + stride ≤ extent n base)) := none) : Progress cursor stride m :=
  ⟨.probe candidate yes.path no.path,
    addCost (candidate.cost + 1) (max yes.idle no.idle),
    addCost (candidate.cost + 1) (max yes.last no.last), yes.advances || no.advances,
    (yes.needsRoom && room.isNone) || no.needsRoom, yes.needsRange || no.needsRange, by
      intro n ctx s
      simp only [Path.probe]
      cases e : (candidate.check ctx.base s.vars).val with
      | none =>
        exact (no.sound ctx s).lift (Nat.succ_le_succ (candidate.check ctx.base s.vars).paid) (Nat.le_max_right ..) (Nat.le_max_right ..)
          (fun e => by simp [e]) right right
      | some j =>
        refine (yes.sound (ctx.extend j) s).lift (Nat.succ_le_succ (candidate.check ctx.base s.vars).paid) (Nat.le_max_left ..) (Nat.le_max_left ..)
          (fun e => by simp [e]) ?_ left
        cases room with
        | none => simp only [Option.isNone_none, Bool.and_true]; exact left
        | some proof => exact fun _ => .inr (proof.down (n := n) ctx.base s.vars (by rw [e]; rfl))⟩

theorem valid (p : Progress cursor stride m) (range : p.needsRange = false)
    (room : p.needsRoom = false) (ctx : Scope bounded m n) (x : State k n) :
    let out : Decision k n Unit := (p.path.run ctx x).val
    if out.next.isSome then
      (out.state.vars[cursor] = x.vars[cursor] ∧ out.work ≤ p.idle) ∨
      (x.vars[cursor].val + stride ≤ out.state.vars[cursor].val ∧
        out.state.vars[cursor].val ≤ extent n ctx.base)
    else out.work ≤ p.last := by
  have h := (p.sound ctx x).2
  dsimp only
  split <;> rename_i e
  · rw [ite_eq_left e] at h
    rcases h with idle | ⟨_, eq, hr, hb⟩
    · exact .inl idle
    · right
      rw [eq, Nat.mod_eq_of_lt (hr range)]
      exact ⟨Nat.le_refl _, hb room (hr range)⟩
  · rwa [ite_eq_right e] at h

end Progress
end V.Borrow.Indexed
