import V.Descent

namespace V.Borrow.Indexed

/-- The address domain is part of the type of a binding. Two buffers of
    equal length still do not share checked positions. -/
inductive Domain where
  | destination
  | reader (slot : Nat)
  deriving DecidableEq, Repr

def readerAt (inputs : List Buffer) (slot : Nat) : Buffer :=
  inputs[slot]?.getD Buffer.empty

def Domain.length (n : Nat) (inputs : List Buffer) : Domain → Nat
  | .destination => n
  | .reader slot => (readerAt inputs slot).data.size

def extent (n : Nat) (inputs : List Buffer) : Nat :=
  n + (inputs.map fun b => b.data.size).sum

theorem Domain.length_le (d : Domain) (n : Nat) (inputs : List Buffer) :
    d.length n inputs ≤ extent n inputs := by
  cases d with
  | destination => exact Nat.le_add_right ..
  | reader slot =>
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    suffices (readerAt inputs slot).data.size ≤ (inputs.map fun b => b.data.size).sum from this
    induction inputs generalizing slot with
    | nil => simp [readerAt, Buffer.empty]
    | cons b rest ih =>
      cases slot with
      | zero => simp [readerAt]
      | succ i => simpa [readerAt] using Nat.le_trans (ih i) (Nat.le_add_left _ b.data.size)

/-- Bounds use the total initialized length. Iteration always uses the
    selected buffer's actual length, even when the public ceiling is loose. -/
structure Limit where
  domain : Domain
  bound : Cost

def Limit.count (limit : Limit) (n : Nat) (inputs : List Buffer) :=
  limit.bound.eval (limit.domain.length n inputs)

theorem Limit.paid (limit : Limit) (n : Nat) (inputs : List Buffer) :
    limit.count n inputs ≤ limit.bound.eval (extent n inputs) :=
  Cost.eval_mono _ (limit.domain.length_le n inputs)

structure Rule where
  Base : Nat → Type
  size : {n : Nat} → Base n → Nat
  Binding : {n : Nat} → Base n → Domain → Type
  Resume : {n : Nat} → Base n → Type

def tree (dir : Direction) : Rule where
  Base := Fin
  size {n} _ := n
  Binding i _ := Successor dir i
  Resume := Successor dir

def bounded : Rule where
  Base _ := List Buffer
  size {n} := extent n
  Binding {n} inputs d := Fin (d.length n inputs)
  Resume _ := Unit

structure Scope (r : Rule) (m : List Domain) (n : Nat) where
  base : r.Base n
  bindings : (i : Fin m.length) → r.Binding base m[i]

def Scope.extend {r : Rule} {m : List Domain} {n : Nat} (ctx : Scope r m n)
    {d : Domain} (j : r.Binding ctx.base d) : Scope r (d :: m) n :=
  ⟨ctx.base, Fin.cases (motive := fun i : Fin (m.length+1) => r.Binding ctx.base (d :: m)[i]) j ctx.bindings⟩

structure Probe (r : Rule) (k : Nat) (d : Domain) where
  cost : Nat
  check : {n : Nat} → (base : r.Base n) → Vector Word k → Timed (Option (r.Binding base d)) cost

/-- Tree walks and standalone guards have constant prices. A repeat
    visit can include another traversal, whose price depends on length.
    Both use the same path operators and the same runtime charges. -/
class Price (α : Type) where
  eval : α → Nat → Nat
  one : α
  prepend : Nat → α → α
  join : α → α → α
  eval_one : ∀ n, eval one n = 1
  eval_prepend : ∀ c a n, eval (prepend c a) n = c + eval a n
  le_join_left : ∀ a b n, eval a n ≤ eval (join a b) n
  le_join_right : ∀ a b n, eval b n ≤ eval (join a b) n

instance : Price Nat where
  eval c _ := c
  one := 1
  prepend := Nat.add
  join := max
  eval_one _ := rfl
  eval_prepend _ _ _ := rfl
  le_join_left a b _ := Nat.le_max_left a b
  le_join_right a b _ := Nat.le_max_right a b

instance : Price Cost where
  eval := Cost.eval
  one := .lit 1
  prepend c a := match a with
    | .lit k => .lit (c + k)
    | _ => .add (.lit c) a
  join := Cost.join
  eval_one _ := rfl
  eval_prepend _ a _ := by cases a <;> rfl
  le_join_left := Cost.le_join_left
  le_join_right := Cost.le_join_right

/-- A path makes one decision and discards its local address scope.
    The price covers every branch including the final decision. -/
structure Path (r : Rule) (k : Nat) (m : List Domain) (α : Type := Nat) [Price α] where
  cost : α
  run : {n : Nat} → (ctx : Scope r m n) → State k n →
    {out : Decision k n (r.Resume ctx.base) // out.work ≤ Price.eval cost (r.size ctx.base)}

namespace Path

variable {r : Rule} {k n : Nat} {m : List Domain} {d : Domain}

def charge {R : Type} {price ceiling : Nat} (amount : Nat)
    (out : {out : Decision k n R // out.work ≤ price}) (h : amount + price ≤ ceiling) :
    {out : Decision k n R // out.work ≤ ceiling} :=
  ⟨{ out.val with work := amount + out.val.work },
    Nat.le_trans (Nat.add_le_add_left out.property _) h⟩

variable {α : Type} [Price α]

def stop : Path r k m α :=
  ⟨Price.one, fun _ s => ⟨⟨s, none, 1⟩, Nat.le_of_eq (Price.eval_one _).symm⟩⟩

def advance (next : {n : Nat} → (ctx : Scope r m n) → r.Resume ctx.base) : Path r k m α :=
  ⟨Price.one, fun ctx s => ⟨⟨s, some (next ctx), 1⟩, Nat.le_of_eq (Price.eval_one _).symm⟩⟩

def step (op : Action k (Scope r m)) (rest : Path r k m α) : Path r k m α :=
  ⟨Price.prepend op.cost rest.cost, fun ctx s =>
    let edit := op.run ctx s
    charge edit.spent (rest.run ctx edit.val) (by
      rw [Price.eval_prepend]
      exact Nat.add_le_add_right edit.paid _)⟩

private theorem left {spent cap : Nat} (paid : spent ≤ cap) (a b : α) (n : Nat) :
    spent + 1 + Price.eval a n ≤ Price.eval (Price.prepend (cap + 1) (Price.join a b)) n := by
  rw [Price.eval_prepend]
  exact Nat.add_le_add (Nat.succ_le_succ paid) (Price.le_join_left ..)

private theorem right {spent cap : Nat} (paid : spent ≤ cap) (a b : α) (n : Nat) :
    spent + 1 + Price.eval b n ≤ Price.eval (Price.prepend (cap + 1) (Price.join a b)) n := by
  rw [Price.eval_prepend]
  exact Nat.add_le_add (Nat.succ_le_succ paid) (Price.le_join_right ..)

def branch {cost : Nat} (test : Vector Word k → Timed Word cost)
    (yes no : Path r k m α) : Path r k m α :=
  ⟨Price.prepend (cost + 1) (Price.join yes.cost no.cost), fun ctx s =>
    let result := test s.vars
    if result.val.val != 0 then
      charge (result.spent + 1) (yes.run ctx s) (left result.paid ..)
    else
      charge (result.spent + 1) (no.run ctx s) (right result.paid ..)⟩

/-- Enter an outer continuation from a successful probe. The path keeps
    its original price and sees precisely the addresses it was checked with. -/
def weaken (tail : Path r k m α) : Path r k (d :: m) α :=
  ⟨tail.cost, fun ctx => tail.run ⟨ctx.base, fun i => ctx.bindings i.succ⟩⟩

theorem weaken_run (tail : Path r k m α) (ctx : Scope r m n) (j : r.Binding ctx.base d)
    (s : State k n) :
    tail.weaken.run (ctx.extend j) s = tail.run ctx s := by
  rfl

def probe (candidate : Probe r k d) (yes : Path r k (d :: m) α) (no : Path r k m α) : Path r k m α :=
  ⟨Price.prepend (candidate.cost + 1) (Price.join yes.cost no.cost), fun ctx s =>
    let result := candidate.check ctx.base s.vars
    match result.val with
    | none => charge (result.spent + 1) (no.run ctx s) (right result.paid ..)
    | some j =>
      charge (result.spent + 1) (yes.run (ctx.extend j) s) (left result.paid ..)⟩

/-- After either arm edits the state, a shared tail runs once in the
    original scope. The bound includes the more expensive arm plus a
    single copy of the tail price. Only the chosen arm pays at runtime. -/
theorem probe_rejoin (p : Probe r k d)
    (hit : Action k (Scope r (d :: m))) (miss : Action k (Scope r m))
    (tail : Path r k m) (ctx : Scope r m n) (s : State k n) :
    let path := probe p (step hit tail.weaken) (step miss tail)
    let checked := p.check ctx.base s.vars
    let arm := match checked.val with
      | some j =>
        let result := hit.run (ctx.extend j) s
        (result.val, result.spent)
      | none =>
        let result := miss.run ctx s
        (result.val, result.spent)
    let out := (tail.run ctx arm.1).val
    path.cost = p.cost + 1 + (max hit.cost miss.cost + tail.cost) ∧
    (path.run ctx s).val = { out with work := checked.spent + 1 + (arm.2 + out.work) } := by
  constructor
  · change p.cost + 1 + max (hit.cost + tail.cost) (miss.cost + tail.cost) = _
    simp
  · cases h : (p.check ctx.base s.vars).val <;> simp [probe, step, h, charge, weaken_run]

def close {dir : Direction} (path : Path (tree dir) k []) : Walk dir k :=
  ⟨path.cost, fun i s => path.run ⟨i, fun i => Fin.elim0 i⟩ s⟩

variable (body : Path bounded k m α) (ctx : Scope bounded m n)

/-- The boolean says whether another visit was requested. In particular
    a break commits all edits and pays for the visit that took it.
    Outer addresses are frozen across all iterations. -/
private def visit : Traversal.Step (Bool × State k n)
  | (false, _) => none
  | (true, s) =>
    let out := (body.run ctx s).val
    some ((out.next.isSome, out.state), out.work)

private theorem visit_paid (s t : Bool × State k n) (work : Nat)
    (h : body.visit ctx s = some (t, work)) : work ≤ Price.eval body.cost (extent n ctx.base) := by
  rcases s with ⟨_ | _, s⟩
  · contradiction
  · exact Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd (Option.some.inj h)).symm)
      (body.run ctx s).property

/-- Exhaustion is an ordinary loop exit. The body's control decisions
    need no termination proof beyond the explicit visit count. -/
def scan (limit : Limit) (s : State k n) : State k n × Nat :=
  let (out, work) := Traversal.run (body.visit ctx) (true, s) 2 (limit.count n ctx.base)
  (out.2, work)

theorem scan_paid (limit : Limit) (s : State k n) :
    (body.scan ctx limit s).2 ≤ 2 + Price.eval body.cost (extent n ctx.base) * limit.bound.eval (extent n ctx.base) :=
  Nat.le_trans (Traversal.paid (body.visit_paid ctx) (true, s) 2 (limit.count n ctx.base))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (limit.paid ..)) _)

theorem scan_empty (limit : Limit) (s : State k n) (empty : limit.count n ctx.base = 0) :
    body.scan ctx limit s = (s, 2) := by
  simp [scan, empty, Traversal.run]

theorem scan_break (limit : Limit) (s : State k n) (positive : 0 < limit.count n ctx.base)
    (stop : (body.run ctx s).val.next = none) :
    let out := (body.run ctx s).val
    body.scan ctx limit s = (out.state, 2 + out.work) := by
  obtain ⟨left, eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have done (t : State k n) : body.visit ctx (false, t) = none := rfl
  simp only [scan, eq, Traversal.run, visit, stop, Option.isSome_none]
  rw [Traversal.stopped (done _)]

def scanCost (limit : Limit) (body : Path bounded k m Cost) : Cost :=
  .add (.lit 2) (.mul body.cost limit.bound)

/-- Only the scan consumes the inner decisions. Its final state goes to
    the enclosing path, whose own decision controls the enclosing loop. -/
def nested (limit : Limit) (body rest : Path bounded k m Cost) : Path bounded k m Cost :=
  ⟨.add (body.scanCost limit) rest.cost, fun ctx s =>
    let result := body.scan ctx limit s
    charge result.2 (rest.run ctx result.1) (Nat.add_le_add_right (body.scan_paid ctx limit s) _)⟩

theorem nested_rejoin (limit : Limit) (body rest : Path bounded k m Cost) (s : State k n) :
    let path := nested limit body rest
    let result := body.scan ctx limit s
    let out := (rest.run ctx result.1).val
    path.cost.eval (extent n ctx.base) =
      2 + body.cost.eval (extent n ctx.base) * limit.bound.eval (extent n ctx.base) +
      rest.cost.eval (extent n ctx.base) ∧
    (path.run ctx s).val = { out with work := result.2 + out.work } :=
  ⟨rfl, rfl⟩

end Path

/-- The proof attached to a scan may use a different price from the
    uniform visit bound. Both execute the same bounded traversal. -/
structure Scan (k : Nat) where
  cost : Cost
  run : {n : Nat} → Scope bounded [] n → State k n → State k n × Nat
  paid : ∀ {n} (ctx : Scope bounded [] n) (s : State k n),
    (run ctx s).2 ≤ cost.eval (extent n ctx.base)

def Scan.uniform (limit : Limit) (path : Path bounded k [] Cost) : Scan k where
  cost := path.scanCost limit
  run ctx := path.scan ctx limit
  paid ctx := path.scan_paid ctx limit

end V.Borrow.Indexed

namespace V.Borrow

def Tail.bounded {k : Nat} {room r : Bool} (scan : Indexed.Scan k)
    (rest : Tail k room r) : Tail k room r :=
  Tail.withIndices scan.cost (scan.run ⟨[], fun i => Fin.elim0 i⟩)
    (scan.paid ⟨[], fun i => Fin.elim0 i⟩) rest

end V.Borrow
