import V.WordSource
import V.IndexChecker

namespace V.Borrow.Indexed.ScanSource

variable {n d : Nat} (f : ArrayFn)

private abbrev Frame (f : ArrayFn) (n : Nat) := State f.params.length n

/-- Read an address as a natural and test it on this particular buffer.
    Execution needs no bound certificate or compiled address. -/
private def locate (n i : Nat) (e : IndexExpr) : Option (Fin n) :=
  let j := addressValue i n e
  if h : j < n then some ⟨j, h⟩ else none

/-- Interpret the linked body directly. Every operation reads the state
    left by the previous one. Fixed array calls belong to a different
    traversal and cannot appear in a checked counted block. -/
def step (i : Nat) (acc : Frame f n × Nat) : IndexStmt → Option (Frame f n × Nat)
  | .load _ e x => do
    let j ← locate n i e
    let k ← (wordIndex f x).toOption
    return ({ acc.1 with vars := acc.1.vars.set k.val acc.1.data[j] k.isLt },
      acc.2 + addressCost e + 1)
  | .store _ e value => do
    let j ← locate n i e
    let (w, ticks) ← WordSource.eval f.params acc.1.vars value
    return ({ acc.1 with data := acc.1.data.set j.val w j.isLt },
      acc.2 + addressCost e + ticks + 1)
  | .swap _ a _ b => do
    let j ← locate n i a
    let k ← locate n i b
    return ({ acc.1 with data := acc.1.data.swap j.val k.val j.isLt k.isLt },
      acc.2 + addressCost a + addressCost b + 4)
  | .set x value => do
    let k ← (wordIndex f x).toOption
    let (w, ticks) ← WordSource.eval f.params acc.1.vars value
    return ({ acc.1 with vars := acc.1.vars.set k.val w k.isLt }, acc.2 + ticks + 1)
  | .call .. => none

def price : IndexStmt → Nat
  | .load _ e _ => addressCost e + 1
  | .store _ e v => addressCost e + v.cost + 1
  | .swap _ a _ b => addressCost a + addressCost b + 4
  | .set _ v => v.cost + 1
  | .call .. => 0

/-- Prepay setup and the last test. A live visit pays a test and an
    advance, then all the instructions at their actual charges. -/
def eval (d : Nat) (ops : List IndexStmt) (s : Frame f n) : Option (Frame f n × Nat) :=
  (List.finRange (n / d)).foldlM
    (fun acc i => ops.foldlM (step f i.val) (acc.1, acc.2 + 2)) (s, 3)

private theorem location {cursor : String} {pos : 0 < d} {e : IndexExpr} {a : Address d}
    (ok : compileAddress cursor f.array d pos e = .ok a) :
    a.cost = addressCost e ∧ ∀ {n} (i : Fin (n / d)), locate n i.val e = some (a.read i) := by
  obtain ⟨hc, he⟩ := compileAddress_spec ok
  exact ⟨hc, fun i => by simp [locate, ← he i, (a.read i).isLt]⟩

private theorem explicit_bind {x : Except String α} {g : α → Except String β} {y : β} :
    x.bind g = .ok y ↔ ∃ a, x = .ok a ∧ g a = .ok y := by
  cases x <;> simp [Except.bind]

private theorem single {cursor : String} {pos : 0 < d} {op : IndexStmt}
    {a : Single f.params.length (fun n => Fin (n / d))}
    (ok : instruction f (compileAddress cursor f.array d pos) op = .ok a) :
    a.action.cost = price op ∧ ∀ {n} (i : Fin (n / d)) (s : Frame f n) (work : Nat),
      step f i.val (s, work) op =
      some ((a.action.run i s).val, work + (a.action.run i s).spent) := by
  cases op <;> simp only [instruction, dbgTrace, bind_ok, explicit_bind,
    pure, Except.pure, Except.ok.injEq] at ok
  case call => contradiction
  case load =>
    obtain ⟨loc, ⟨_, _, addr, ha, hl⟩, k, hk, rfl⟩ := ok
    have : addr = loc := by split at hl <;> exact Except.ok.inj hl
    subst loc
    obtain ⟨hc, he⟩ := location f ha
    simp [step, price, he, hk, Except.toOption, Single.load, Action.load, Timed.full, hc, Nat.add_assoc]
  case store =>
    obtain ⟨v, hv, loc, ⟨_, _, addr, ha, hl⟩, rfl⟩ := ok
    have : addr = loc := by split at hl <;> exact Except.ok.inj hl
    subst loc
    obtain ⟨hc, he⟩ := location f ha
    obtain ⟨cv, ev⟩ := WordSource.adequate _ hv
    simp [step, price, he, ev, Single.store, Action.store, Timed.full, Timed.bind, Timed.map,
      Timed.add, hc, cv, Nat.add_assoc]
  case swap =>
    obtain ⟨l, ⟨_, _, a, ha, hl⟩, r, ⟨_, _, b, hb, hr⟩, rfl⟩ := ok
    have : a = l := by split at hl <;> exact Except.ok.inj hl
    subst l
    have : b = r := by split at hr <;> exact Except.ok.inj hr
    subst r
    obtain ⟨ca, ea⟩ := location f ha
    obtain ⟨cb, eb⟩ := location f hb
    simp [step, price, ea, eb, Single.swap, Action.swap, Timed.full, ca, cb, Nat.add_assoc]
  case set =>
    obtain ⟨v, hv, k, hk, rfl⟩ := ok
    obtain ⟨cv, ev⟩ := WordSource.adequate _ hv
    simp [step, price, hk, Except.toOption, ev, Single.assign, Action.assign, Timed.map, Timed.add, cv, Nat.add_assoc]

private abbrev Body (f : ArrayFn) (d : Nat) :=
  ModeledAction f.params.length (fun n => Fin (n / d))

private def append (cursor : String) (pos : 0 < d) (acc : Body f d) (op : IndexStmt) :
    Except String (Body f d) := do
  return acc.seq (← instruction f (compileAddress cursor f.array d pos) op).toModeledAction

private theorem block {cursor : String} {pos : 0 < d} {ops : List IndexStmt}
    {a b : Body f d} (ok : ops.foldlM (append f cursor pos) a = .ok b) :
    b.action.cost = a.action.cost + (ops.map price).sum ∧
    ∀ {n} (i : Fin (n / d)) (s : Frame f n) (work : Nat),
      ops.foldlM (step f i.val) ((a.action.run i s).val, work + (a.action.run i s).spent) =
        some ((b.action.run i s).val, work + (b.action.run i s).spent) := by
  induction ops generalizing a with
  | nil =>
    rw [List.foldlM_nil] at ok
    cases ok
    exact ⟨by simp, fun _ _ _ => rfl⟩
  | cons op ops ih =>
    rw [List.foldlM_cons, bind_ok] at ok
    obtain ⟨next, hn, rest⟩ := ok
    rw [append, bind_ok] at hn
    obtain ⟨e, he, hn⟩ := hn
    cases hn
    obtain ⟨cost, go⟩ := ih rest
    constructor
    · have first := (single f he).1
      simp only [cost, List.map_cons, List.sum_cons, ModeledAction.seq, Action.seq, first, Nat.add_assoc]
    · intro n i s work
      rw [List.foldlM_cons, (single f he).2 i]
      simpa only [bind, Option.bind, ModeledAction.seq, Action.seq, Timed.bind, Nat.add_assoc] using go i s work

private theorem loop (b : Block f.params.length d) (ops : List IndexStmt)
    (agree : ∀ (i : Fin (n / d)) (s : Frame f n) (work : Nat),
      ops.foldlM (step f i.val) (s, work) =
        some ((b.run i s).val, work + (b.run i s).spent))
    (s : Frame f n) : eval f d ops s = some (b.scan s) := by
  suffices ∀ (left work : Nat) (h : left ≤ n / d) (s : Frame f n),
      ((List.finRange (n / d)).drop (n / d - left)).foldlM
        (fun acc i => ops.foldlM (step f i.val) (acc.1, acc.2 + 2)) (s, work + 1) =
        some (b.go s work left h) by
    simpa [eval, Block.scan] using this (n / d) 2 (Nat.le_refl _) s
  intro left
  induction left with
  | zero =>
    have done : (List.finRange (n / d)).length ≤ n / d := by simp
    simp [Block.go, List.drop_of_length_le done]
  | succ left ih =>
    intro work h s
    have live : n / d - (left + 1) < (List.finRange (n / d)).length := by
      rw [List.length_finRange]; omega
    rw [Block.go, List.drop_eq_getElem_cons live, List.foldlM_cons, List.getElem_finRange]
    dsimp only
    rw [agree, show n / d - (left + 1) + 1 = n / d - left by omega]
    simpa only [bind, Option.bind, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using!
      ih (work + ((b.run ⟨n / d - (left + 1), by omega⟩ s).spent + 2)) (by omega)
        (b.run ⟨n / d - (left + 1), by omega⟩ s).val

/-- Every successful counted compilation agrees with source evaluation
    on the entire state and actual work. Its price is the syntax sum. -/
theorem adequate {cursor : String} {pos : 0 < d} {ops : List IndexStmt}
    {b : Block f.params.length d} (ok : compileIndexed f cursor d pos ops = .ok b) :
    b.cost = (ops.map price).sum ∧ ∀ {n} (s : State f.params.length n),
      eval f d ops s = some (b.scan s) := by
  unfold compileIndexed at ok
  cases h : compileCounted f cursor d pos ops <;> rw [h] at ok
  · contradiction
  cases ok
  rw [compileCounted, bind_ok] at h
  obtain ⟨_, _, h⟩ := h
  obtain ⟨priceEq, agrees⟩ := block f (a := .skip) (cursor := cursor) (pos := pos) h
  constructor
  · simpa only [ModeledAction.skip, Action.skip, Nat.zero_add] using priceEq
  · intro n s
    exact loop f _ ops agrees s

end V.Borrow.Indexed.ScanSource
