import V.ArrayExpr
import V.LinearTime

namespace V.Borrow

variable {k : Nat} {r : Bool}

/-- After any fallible reservation, the tail only edits existing words
    and optionally appends once into a proven spare slot. -/
structure TailOut (b : Buffer) (limit depth : Nat) (room r : Bool) where
  result : Result r
  after : Buffer
  work : Nat
  paid : work ≤ limit
  capacity : after.capacity = b.capacity
  length : b.data.size ≤ after.data.size ∧ after.data.size ≤ b.data.size + room.toNat
  peak : Fin (depth + 1)

structure Tail (k : Nat) (room r : Bool) where
  bound : Cost
  depth : Nat := 0
  run : (b : Buffer) → Vector Word k → (room = true → b.data.size < b.capacity) →
    TailOut b (bound.eval b.data.size) depth room r
  /-- An independent estimate when the entry words are known. Its size
      variable is the initialized length, just as in the ordinary bound. -/
  wordBound : Option {price : Linear.Time k // ∀ b args h,
    (run b args h).work ≤ price.eval b.data.size args} := none

variable {room : Bool}

private def guardCost (c : Cost) (cost : Nat := 1) (test : Nat := 1) : Cost := .add (.lit test) ((Cost.lit cost).join c)

private theorem guardBound (c : Cost) (n : Nat) (cost : Nat := 1) (test : Nat := 1) :
    test + cost ≤ (guardCost c cost test).eval n ∧ test + c.eval n ≤ (guardCost c cost test).eval n :=
  ⟨Nat.add_le_add_left (Cost.le_join_left (.lit cost) c n) test,
   Nat.add_le_add_left (Cost.le_join_right (.lit cost) c n) test⟩

namespace Tail

def quote (p : Tail k room r) (n : Nat) (args : Vector Word k) : Nat :=
  match p.wordBound with
  | none => p.bound.eval n
  | some price => min (p.bound.eval n) (price.val.eval n args)

theorem quotePaid (p : Tail k room r) (b : Buffer) (args : Vector Word k)
    (h : room = true → b.data.size < b.capacity) :
    (p.run b args h).work ≤ p.quote b.data.size args := by
  unfold quote
  split
  · exact (p.run b args h).paid
  · rename_i price _
    exact Nat.le_min.mpr ⟨(p.run b args h).paid, price.property b args h⟩

theorem quote_le (p : Tail k room r) (n : Nat) (args : Vector Word k) :
    p.quote n args ≤ p.bound.eval n := by
  unfold quote
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

def finish : Tail k room false where
  bound := .lit 0
  run b _ _ := ⟨.done, b, 0, Nat.le_refl _, rfl, by omega, 0⟩

def exit (ret : Exit (Vector Word k) r) : Tail k room r where
  bound := .lit ret.cost
  run b args _ :=
    let out := ret.run args
    ⟨out.val, b, out.spent, out.paid, rfl, by omega, 0⟩

/-- Appending consumes the slot. A fixed continuation sees exactly one
    additional initialized word and cannot spend the same slot again. -/
def push {cost : Nat} (value : Vector Word k → Timed Word cost) (rest : Tail k false r) : Tail k true r where
  bound := .add (.lit cost) (Cost.shift 1 rest.bound)
  depth := rest.depth
  run b args h :=
    let input := value args
    let a : Buffer := ⟨b.data.push input.val, b.capacity, by rw [Array.size_push]; exact h rfl⟩
    let out := rest.run a args (by simp)
    have size : a.data.size = b.data.size + 1 := Array.size_push ..
    have paid : out.work ≤ (Cost.shift 1 rest.bound).eval b.data.size := by
      rw [Cost.eval_shift, ← size]
      exact out.paid
    ⟨out.result, out.after, input.spent + out.work, Nat.add_le_add input.paid paid, out.capacity,
      by have := out.length; simp only [Bool.toNat_true, Bool.toNat_false] at *; omega, out.peak⟩

/-- Both alternatives inherit identical entry permissions. They can
    consume a spare slot independently and can have different call depths. -/
def branch (test : Condition (Vector Word k)) (yes no : Tail k room r) :
    Tail k room r where
  bound := .add (.lit test.cost) (yes.bound.join no.bound)
  depth := max yes.depth no.depth
  run b args h :=
    let decision := test.run args
    if decision.val then
      let out := yes.run b args h
      ⟨out.result, out.after, decision.spent + out.work,
        Nat.add_le_add decision.paid (Nat.le_trans out.paid (Cost.le_join_left ..)),
        out.capacity, out.length, out.peak.castLE (Nat.succ_le_succ (Nat.le_max_left ..))⟩
    else
      let out := no.run b args h
      ⟨out.result, out.after, decision.spent + out.work,
        Nat.add_le_add decision.paid (Nat.le_trans out.paid (Cost.le_join_right ..)),
        out.capacity, out.length, out.peak.castLE (Nat.succ_le_succ (Nat.le_max_right ..))⟩

def guardReturn (test : Condition (Vector Word k)) (ret : Exit (Vector Word k) r)
    (rest : Tail k room r) : Tail k room r where
  depth := rest.depth
  bound := guardCost rest.bound ret.cost test.cost
  run b args h :=
    let bound := guardBound rest.bound b.data.size ret.cost test.cost
    let decision := test.run args
    if decision.val then
      let out := ret.run args
      ⟨out.val, b, decision.spent + out.spent,
        Nat.le_trans (Nat.add_le_add decision.paid out.paid) bound.1, rfl, by omega, 0⟩
    else
      let out := rest.run b args h
      ⟨out.result, out.after, decision.spent + out.work, Nat.le_trans (Nat.add_le_add decision.paid out.paid) bound.2,
        out.capacity, out.length, out.peak⟩
  wordBound := rest.wordBound.map fun price =>
    ⟨(Linear.Time.const test.cost).add ((Linear.Time.const ret.cost).join price.val), fun b args h => by
      have guardPaid := (test.run args).paid
      have hi := Linear.Time.eval_join (.const ret.cost) price.val b.data.size args
      have := (ret.run args).paid
      have paid := price.property b args h
      simp only [Linear.Time.eval_const] at hi
      simp only [Linear.Time.eval_add, Linear.Time.eval_const]
      split <;> dsimp only <;> omega⟩

def guardEq (x : Fin k) (v : Word) (ret : Exit (Vector Word k) r)
    (rest : Tail k room r) : Tail k room r :=
  guardReturn (.eqLit (fun args => args[x]) v) ret rest

/-- The continuation sees all writes up to an early return or exhaustion.
    Both scan forms use the same result, length and resource accounting. -/
def resume (rest : Tail k room r) (b : Buffer) (h : room = true → b.data.size < b.capacity)
    (pass : Body.Pass k b.data.size r) (limit : Nat)
    (paid : pass.work ≤ limit ∧ (pass.returned = none → pass.work + rest.bound.eval b.data.size ≤ limit)) :
    {out : TailOut b limit rest.depth room r // out.work ≤ pass.work + rest.bound.eval b.data.size} :=
  let mid : Buffer := ⟨pass.data.toArray, b.capacity, by simpa using b.fits⟩
  have len : mid.data.size = b.data.size := pass.data.size_toArray
  match ret : pass.returned with
  | some result => ⟨⟨result, mid, pass.work, paid.1, rfl, by omega, 0⟩, Nat.le_add_right _ _⟩
  | none =>
    let out := rest.run mid pass.args (by rw [len]; exact h)
    have small : out.work ≤ rest.bound.eval b.data.size := by rw [← len]; exact out.paid
    have total := Nat.add_le_add_left small pass.work
    ⟨⟨out.result, out.after, pass.work + out.work, Nat.le_trans total (paid.2 ret),
      out.capacity, by rw [← len]; exact out.length, out.peak⟩, total⟩

def each (body : Body k r) (rest : Tail k room r) (reverse : Bool) : Tail k room r where
  depth := rest.depth
  bound := body.loopBound rest.bound
  run b args h :=
    (rest.resume b h (body.scan b.data.toVector args reverse).val _
      (body.scan_cost b.data.toVector args rest.bound reverse)).val

def assignTimed (update : Vector Word k → Timed (Vector Word k) cost)
    (rest : Tail k room r) : Tail k room r where
  bound := .add (.lit cost) rest.bound
  depth := rest.depth
  run b args h :=
    let step := update args
    let out := rest.run b step.val h
    ⟨out.result, out.after, step.spent + out.work, Nat.add_le_add step.paid out.paid,
      out.capacity, out.length, out.peak⟩

def assign (cost : Nat) (update : Vector Word k → Vector Word k) (rest : Tail k room r) :
    Tail k room r :=
  assignTimed (fun args => .full (update args) cost) rest

def exportBound (p : Tail k room r) (c : Cost) (h : ∀ n, p.bound.eval n ≤ c.eval n) : Tail k room r where
  bound := c
  depth := p.depth
  run b args hr :=
    let out := p.run b args hr
    ⟨out.result, out.after, out.work, Nat.le_trans out.paid (h _),
      out.capacity, out.length, out.peak⟩

/-- Normalizing the length bound preserves the independent word proof.
    Publishing an explicit budget through exportBound hides that proof. -/
def reprice (p : Tail k room r) (c : Cost) (h : ∀ n, p.bound.eval n ≤ c.eval n) : Tail k room r :=
  { p.exportBound c h with
    wordBound := p.wordBound.map fun v => ⟨v.val, v.property⟩ }

/-- A word must be bound to an existing local. A void call has no write. -/
inductive Destination (k : Nat) : Bool → Type where
  | discard : Destination k false
  | into (index : Fin k) : Destination k true

def Destination.store : Destination k r → Result r → Vector Word k → Vector Word k
  | .discard, .done, args => args
  | .into i, .word x, args => args.set i.val x i.isLt

/-- One fixed call, shared by ordinary edits and visits under checked
    positions. Its argument reader sees only the caller's word frame. -/
structure FixedCall (k : Nat) where
  {arity : Nat}
  {returns : Bool}
  callee : Tail arity false returns
  dest : Destination k returns
  cost : Nat
  pass : Vector Word k → Timed (Vector Word arity) cost
  dispatch : Nat

namespace FixedCall

def bound (c : FixedCall k) : Cost :=
  .add (.lit (c.dispatch + c.cost + c.returns.toNat)) c.callee.bound

def depth (c : FixedCall k) := c.dispatch + c.callee.depth

structure Receipt (c : FixedCall k) (b : Buffer) where
  after : Buffer
  vars : Vector Word k
  work : Nat
  paid : work ≤ c.bound.eval b.data.size
  capacity : after.capacity = b.capacity
  length : after.data.size = b.data.size
  peak : Fin (c.depth + 1)

/-- A helper returns to its caller even on an early return. The child
    finishes before its result is written into the caller's frame. -/
def run (c : FixedCall k) (b : Buffer) (args : Vector Word k) : Receipt c b :=
  let input := c.pass args
  let sub := c.callee.run b input.val (by simp)
  have len : sub.after.data.size = b.data.size := by
    have h := sub.length
    simp only [Bool.toNat_false, Nat.add_zero] at h
    exact Nat.le_antisymm h.2 h.1
  ⟨sub.after, c.dest.store sub.result args, c.dispatch + input.spent + c.returns.toNat + sub.work,
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left input.paid _) _) sub.paid,
    sub.capacity, len, ⟨c.dispatch + sub.peak.val, by unfold depth; have := sub.peak.isLt; omega⟩⟩

def before (c : FixedCall k) (rest : Tail k room r) : Tail k room r where
  bound := .add c.bound rest.bound
  depth := max c.depth rest.depth
  run b args hr :=
    let sub := c.run b args
    let out := rest.run sub.after sub.vars (by rw [sub.length, sub.capacity]; exact hr)
    have paid : out.work ≤ rest.bound.eval b.data.size := by rw [← sub.length]; exact out.paid
    ⟨out.result, out.after, sub.work + out.work, Nat.add_le_add sub.paid paid,
      out.capacity.trans sub.capacity, by rw [← sub.length]; exact out.length,
      ⟨max sub.peak.val out.peak.val, by have := sub.peak.isLt; have := out.peak.isLt; omega⟩⟩

end FixedCall

def call {j : Nat} {s : Bool} (callee : Tail j false s) (dest : Destination k s) (cost : Nat)
    (pass : Vector Word k → Timed (Vector Word j) cost) (rest : Tail k room r)
    (dispatch : Nat := 1) : Tail k room r :=
  FixedCall.before ⟨callee, dest, cost, pass, dispatch⟩ rest

/-- A fixed tail also satisfies the weaker length guarantee after reserve. -/
def allowSpare (p : Tail k false r) : Tail k room r where
  bound := p.bound
  depth := p.depth
  run b args _ :=
    let out := p.run b args (by simp)
    ⟨out.result, out.after, out.work, out.paid, out.capacity,
      by have := out.length; simp only [Bool.toNat_false] at this; omega, out.peak⟩

/-- A fixed callee can pass its result directly to the enclosing caller,
    including when a previous reserve established a spare slot. -/
def forward {j : Nat} (callee : Tail j false r) (cost : Nat)
    (pass : Vector Word k → Vector Word j)
    (dispatch : Nat := 1) : Tail k false r where
  bound := .add (.lit (dispatch + cost)) callee.bound
  depth := dispatch + callee.depth
  run b args _ :=
    let out := callee.run b (pass args) (by simp)
    ⟨out.result, out.after, dispatch + cost + out.work, Nat.add_le_add_left out.paid _,
      out.capacity, out.length, ⟨dispatch + out.peak.val, by have := out.peak.isLt; omega⟩⟩

end Tail

/-- Refusing an allocation never fabricates a word, even when zero is a
    valid successful value. The tag is the single source of exit status. -/
inductive Completion (r : Bool) where
  | ok (value : Result r)
  | full

def Completion.word? : Completion r → Option Word
  | .ok v => v.word?
  | .full => none

def Completion.isFull : Completion r → Bool
  | .ok _ => false
  | .full => true

/-- Every exit returns the exclusive owner. A failed request for space
    additionally guarantees that no write or allocation has taken place. -/
structure Outcome (b : Buffer) (available limit depth : Nat) (r : Bool) where
  result : Completion r
  after : Buffer
  work : Nat
  scratch : Nat
  paid : work ≤ limit
  fits : after.capacity + scratch ≤ b.capacity + available
  /-- Even with unlimited space, at most one new block coexists with the old one. -/
  storage : after.capacity + scratch ≤ b.capacity + max 1 (2 * b.capacity)
  length : b.data.size ≤ after.data.size ∧ after.data.size ≤ b.data.size + 1
  unchanged : result.isFull = true → after = b ∧ scratch = 0
  peak : Fin (depth + 1)

def Outcome.full {b : Buffer} {space limit depth : Nat} (o : Outcome b space limit depth r) :=
  o.result.isFull

def Outcome.refund {b : Buffer} {space limit depth : Nat} (o : Outcome b space limit depth r) :=
  limit - o.work

theorem Outcome.accounted {b : Buffer} {space limit depth : Nat} (o : Outcome b space limit depth r) :
    o.work + o.refund = limit := Nat.add_sub_of_le o.paid

structure Program (k : Nat) (r : Bool) where
  bound : Cost
  /-- Work guaranteed when entry capacity already covers one more word. -/
  spareBound : Cost
  depth : Nat := 0
  run : (b : Buffer) → Vector Word k → (available : Nat) →
    Outcome b available (bound.eval b.data.size) depth r
  sparePaid : ∀ (b : Buffer) (args : Vector Word k) (available : Nat),
    b.data.size < b.capacity →
    (run b args available).work ≤ spareBound.eval b.data.size
  spare : ∀ (b : Buffer) (args : Vector Word k) (available : Nat),
    b.data.size < b.capacity →
    let out := run b args available
    out.full = false ∧ out.after.capacity = b.capacity ∧ out.scratch = 0

namespace Program

def plain (rest : Tail k false r) : Program k r where
  bound := rest.bound
  spareBound := rest.bound
  depth := rest.depth
  run b args space :=
    let out := rest.run b args (by simp)
    ⟨.ok out.result, out.after, out.work, 0, out.paid,
      by rw [out.capacity]; omega, by rw [out.capacity]; omega,
      by have := out.length; simp only [Bool.toNat_false] at this; omega, by simp [Completion.isFull], out.peak⟩
  sparePaid b args _ _ := (rest.run b args (by simp)).paid
  spare b args _ _ := ⟨rfl, (rest.run b args (by simp)).capacity, rfl⟩

def guardReturn (test : Condition (Vector Word k)) (ret : Exit (Vector Word k) r)
    (rest : Program k r) : Program k r where
  depth := rest.depth
  bound := guardCost rest.bound ret.cost test.cost
  spareBound := guardCost rest.spareBound ret.cost test.cost
  run b args space :=
    let bound := guardBound rest.bound b.data.size ret.cost test.cost
    let decision := test.run args
    if decision.val then
      let out := ret.run args
      ⟨.ok out.val, b, decision.spent + out.spent, 0,
        Nat.le_trans (Nat.add_le_add decision.paid out.paid) bound.1, by omega, by omega,
        by omega, by simp [Completion.isFull], 0⟩
    else
      let out := rest.run b args space
      ⟨out.result, out.after, decision.spent + out.work, out.scratch,
        Nat.le_trans (Nat.add_le_add decision.paid out.paid) bound.2,
        out.fits, out.storage, out.length, out.unchanged, out.peak⟩
  sparePaid b args space room := by
    have price := guardBound rest.spareBound b.data.size ret.cost test.cost
    dsimp only
    split
    · exact Nat.le_trans (Nat.add_le_add (test.run args).paid (ret.run args).paid) price.1
    · exact Nat.le_trans (Nat.add_le_add (test.run args).paid (rest.sparePaid b args space room)) price.2
  spare b args space room := by
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl⟩
    · exact rest.spare b args space room

def guardEq (x : Fin k) (v : Word) (ret : Exit (Vector Word k) r)
    (rest : Program k r) : Program k r :=
  guardReturn (.eqLit (fun args => args[x]) v) ret rest

/-- Only a read-only prefix precedes this test. A resize acquires the entire
    new block before freeing the old one. No resize is needed for a spare slot. -/
def reserve (rest : Tail k true r) : Program k r where
  depth := rest.depth
  bound := guardCost (.add .param rest.bound)
  spareBound := .add (.lit 1) rest.bound
  run b args space :=
    let bound := guardBound (.add .param rest.bound) b.data.size
    have enough : 1 + (b.data.size + rest.bound.eval b.data.size) ≤ _ := bound.2
    if spare : b.data.size < b.capacity then
      let out := rest.run b args (fun _ => spare)
      ⟨.ok out.result, out.after, 1 + out.work, 0, by have := out.paid; omega,
        by rw [out.capacity]; omega, by rw [out.capacity]; omega,
        out.length, by simp [Completion.isFull], out.peak⟩
    else
      let cap := max 1 (2 * b.capacity)
      if fits : cap ≤ space then
        have room : b.data.size < cap := by have := b.fits; unfold cap; omega
        let grown : Buffer := ⟨b.data, cap, Nat.le_of_lt room⟩
        let out := rest.run grown args (fun _ => room)
        ⟨.ok out.result, out.after, 1 + (b.data.size + out.work), b.capacity,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left out.paid _) _) enough,
          by rw [out.capacity]; change cap + _ ≤ _; omega,
          by rw [out.capacity]; exact Nat.le_of_eq (Nat.add_comm cap b.capacity),
          out.length, by simp [Completion.isFull], out.peak⟩
      else
        ⟨.full, b, 2, 0, bound.1, by omega, by omega, by omega, by simp [Completion.isFull], 0⟩
  sparePaid b args _ room := by
    dsimp only
    rw [dite_eq_left room]
    exact Nat.add_le_add_left (rest.run b args (fun _ => room)).paid 1
  spare b args _ room := by
    dsimp only
    split
    · exact ⟨rfl, (rest.run b args (fun _ => room)).capacity, rfl⟩
    · contradiction

/-- Change both prices without changing the run or its storage guarantees. -/
def reprice (p : Program k r) (c spare : Cost) (h : ∀ n, p.bound.eval n ≤ c.eval n)
    (hs : ∀ b args space, b.data.size < b.capacity →
      (p.run b args space).work ≤ spare.eval b.data.size) : Program k r where
  bound := c
  spareBound := spare
  depth := p.depth
  run b args space :=
    let out := p.run b args space
    ⟨out.result, out.after, out.work, out.scratch, Nat.le_trans out.paid (h _),
      out.fits, out.storage, out.length, out.unchanged, out.peak⟩
  sparePaid := hs
  spare := p.spare

/-- A published budget applies to all direct callers, including prepared calls. -/
def exportBound (p : Program k r) (c : Cost) (h : ∀ n, p.bound.eval n ≤ c.eval n) : Program k r :=
  p.reprice c c h fun b args space _ => Nat.le_trans (p.run b args space).paid (h _)

/-- An untouched array may be forwarded to a fallible callee. Its refusal
    returns the original owner through the whole enclosing call chain. -/
def forwardTimed {j : Nat} (callee : Program j r) (cost : Nat)
    (pass : Vector Word k → Timed (Vector Word j) cost)
    (dispatch : Nat := 1) : Program k r where
  bound := .add (.lit (dispatch + cost)) callee.bound
  spareBound := .add (.lit (dispatch + cost)) callee.spareBound
  depth := dispatch + callee.depth
  run b args space :=
    let input := pass args
    let out := callee.run b input.val space
    ⟨out.result, out.after, dispatch + input.spent + out.work, out.scratch,
      Nat.add_le_add (Nat.add_le_add_left input.paid dispatch) out.paid,
      out.fits, out.storage, out.length, out.unchanged, ⟨dispatch + out.peak.val, by have := out.peak.isLt; omega⟩⟩
  sparePaid b args space room :=
    Nat.add_le_add (Nat.add_le_add_left (pass args).paid dispatch)
      (callee.sparePaid b (pass args).val space room)
  spare b args space room := callee.spare b (pass args).val space room

def forward {j : Nat} (callee : Program j r) (cost : Nat)
    (pass : Vector Word k → Vector Word j) (dispatch : Nat := 1) : Program k r :=
  callee.forwardTimed cost (fun args => .full (pass args) cost) dispatch

/-- A guard at entry and an unsuccessful reservation have the same
    two-step receipt. Only the status selects a different continuation. -/
def Immediate {b : Buffer} {space limit depth : Nat} (out : Outcome b space limit depth r)
    (failure : Bool) : Prop :=
  out.full = failure ∧ out.after = b ∧ out.scratch = 0 ∧
    out.work = 2 ∧ out.refund = limit - 2

theorem guard_receipt (p : Program k false) (i : Fin k) (v : Word) (b : Buffer)
    (args : Vector Word k) (space : Nat) (hit : args[i] = v) :
    Immediate ((guardEq i v .bare p).run b args space) false := by
  change args[i.val] = v at hit
  simp [Immediate, guardEq, guardReturn, Condition.eqLit, Timed.full, hit, Outcome.refund, Outcome.full, Completion.isFull, Exit.bare]

theorem guard_word_receipt (test : Condition (Vector Word k)) (p : Program k true)
    (b : Buffer) (args : Vector Word k) (space cost : Nat)
    (evalWord : Vector Word k → Timed Word cost) (hit : (test.run args).val = true) :
    let guarded := Program.guardReturn test (.word evalWord) p
    let out := guarded.run b args space
    out.result = .ok (.word (evalWord args).val) ∧ out.after = b ∧ out.scratch = 0 ∧
    out.work = (test.run args).spent + (1 + (evalWord args).spent) ∧
    out.refund = guarded.bound.eval b.data.size - ((test.run args).spent + (1 + (evalWord args).spent)) := by
  simp [Program.guardReturn, Exit.word, hit, Outcome.refund]

theorem refusal_receipt (rest : Tail k true r) (b : Buffer)
    (args : Vector Word k) (space : Nat) (full : b.data.size = b.capacity)
    (short : space < max 1 (2 * b.capacity)) :
    Immediate ((reserve rest).run b args space) true := by
  have noSpare : ¬ b.data.size < b.capacity := by omega
  simp [Immediate, reserve, noSpare, Nat.not_le_of_gt short, Outcome.refund, Outcome.full, Completion.isFull]

end Program
end V.Borrow
