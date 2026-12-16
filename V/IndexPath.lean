import V.Descent

namespace V.Borrow.Indexed

/-- The address domain is part of the type of a binding. Two buffers of
    equal length still do not share checked positions. -/
inductive Domain where
  | destination
  | reader (slot : Nat)
  | groups (base : Domain) (width : Nat)
  deriving DecidableEq, Repr

def readerAt (inputs : List Buffer) (slot : Nat) : Buffer :=
  inputs[slot]?.getD Buffer.empty

def Domain.length (n : Nat) (inputs : List Buffer) : Domain → Nat
  | .groups base width => base.length n inputs / width
  | .destination => n
  | .reader slot => (readerAt inputs slot).data.size

def extent (n : Nat) (inputs : List Buffer) : Nat :=
  n + (inputs.map fun b => b.data.size).sum

theorem Domain.length_le (d : Domain) (n : Nat) (inputs : List Buffer) :
    d.length n inputs ≤ extent n inputs := by
  induction d with
  | groups base width ih => exact Nat.le_trans (Nat.div_le_self ..) ih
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
  -- Fixed calls see the original capacity, including any reserved slot.
  spare : Nat

def Scope.extend {r : Rule} {m : List Domain} {n : Nat} (ctx : Scope r m n)
    {d : Domain} (j : r.Binding ctx.base d) : Scope r (d :: m) n :=
  ⟨ctx.base, Fin.cases (motive := fun i : Fin (m.length+1) => r.Binding ctx.base (d :: m)[i]) j ctx.bindings, ctx.spare⟩

structure Probe (r : Rule) (k : Nat) (d : Domain) where
  cost : Nat
  check : {n : Nat} → (base : r.Base n) → Vector Word k → Timed (Option (r.Binding base d)) cost

/-- Tree walks and amortized visits use constant path prices.
    Ordinary visits and standalone guards can call a helper whose price
    depends on length. Both use the same control and work rules. -/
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

structure PathResult (k n : Nat) (R : Type) (price depth : Nat) where
  val : Decision k n R
  property : val.work ≤ price
  peak : Fin (depth + 1)

/-- A path makes one decision and discards its local address scope.
    The price covers every branch including the final decision. -/
structure Path (r : Rule) (k : Nat) (m : List Domain) (α : Type := Nat) [Price α] where
  cost : α
  depth : Nat
  run : {n : Nat} → (ctx : Scope r m n) → State k n →
    PathResult k n (r.Resume ctx.base) (Price.eval cost (r.size ctx.base)) depth

namespace Path

variable {r : Rule} {k n : Nat} {m : List Domain} {d : Domain}

def charge {R : Type} {price ceiling depth : Nat} (amount : Nat)
    (out : PathResult k n R price depth) (h : amount + price ≤ ceiling) :
    PathResult k n R ceiling depth :=
  ⟨{ out.val with work := amount + out.val.work },
    Nat.le_trans (Nat.add_le_add_left out.property _) h, out.peak⟩

private def widen {R : Type} {price a b : Nat} (out : PathResult k n R price a)
    (h : a ≤ b) : PathResult k n R price b :=
  ⟨out.val, out.property, out.peak.castLE (Nat.succ_le_succ h)⟩

@[simp] theorem widen_val {R : Type} {price a b : Nat} (out : PathResult k n R price a)
    (h : a ≤ b) : (widen out h).val = out.val := rfl

variable {α : Type} [Price α]

def stop : Path r k m α :=
  ⟨Price.one, 0, fun _ s => ⟨⟨s, none, 1⟩, Nat.le_of_eq (Price.eval_one _).symm, 0⟩⟩

def advance (next : {n : Nat} → (ctx : Scope r m n) → r.Resume ctx.base) : Path r k m α :=
  ⟨Price.one, 0, fun ctx s => ⟨⟨s, some (next ctx), 1⟩, Nat.le_of_eq (Price.eval_one _).symm, 0⟩⟩

def step (op : Action k (Scope r m)) (rest : Path r k m α) : Path r k m α :=
  ⟨Price.prepend op.cost rest.cost, rest.depth, fun ctx s =>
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
  ⟨Price.prepend (cost + 1) (Price.join yes.cost no.cost), max yes.depth no.depth, fun ctx s =>
    let result := test s.vars
    if result.val.val != 0 then
      charge (result.spent + 1) (widen (yes.run ctx s) (Nat.le_max_left ..)) (left result.paid ..)
    else
      charge (result.spent + 1) (widen (no.run ctx s) (Nat.le_max_right ..)) (right result.paid ..)⟩

/-- Enter an outer continuation from a successful probe. The path keeps
    its original price and sees precisely the addresses it was checked with. -/
def weaken (tail : Path r k m α) : Path r k (d :: m) α :=
  ⟨tail.cost, tail.depth, fun ctx => tail.run ⟨ctx.base, fun i => ctx.bindings i.succ, ctx.spare⟩⟩

theorem weaken_run (tail : Path r k m α) (ctx : Scope r m n) (j : r.Binding ctx.base d)
    (s : State k n) :
    tail.weaken.run (ctx.extend j) s = tail.run ctx s := by
  rfl

def probe (candidate : Probe r k d) (yes : Path r k (d :: m) α) (no : Path r k m α) : Path r k m α :=
  ⟨Price.prepend (candidate.cost + 1) (Price.join yes.cost no.cost), max yes.depth no.depth, fun ctx s =>
    let result := candidate.check ctx.base s.vars
    match result.val with
    | none => charge (result.spent + 1) (widen (no.run ctx s) (Nat.le_max_right ..)) (right result.paid ..)
    | some j =>
      charge (result.spent + 1) (widen (yes.run (ctx.extend j) s) (Nat.le_max_left ..)) (left result.paid ..)⟩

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
  · cases h : (p.check ctx.base s.vars).val <;> simp [probe, step, h, charge, widen, weaken_run]

def close {dir : Direction} (path : Path (tree dir) k []) : Walk dir k :=
  ⟨path.cost, fun i s =>
    let out := path.run ⟨i, fun i => Fin.elim0 i, 0⟩ s
    ⟨out.val, out.property⟩⟩

variable (body : Path bounded k m α) (ctx : Scope bounded m n)

/-- The boolean says whether another visit was requested. In particular
    a break commits all edits and pays for the visit that took it.
    Outer addresses are frozen across all iterations. -/
private def visit : Traversal.Step (Bool × State k n × Fin (body.depth + 1))
  | (false, _) => none
  | (true, s, peak) =>
    let out := body.run ctx s
    some ((out.val.next.isSome, out.val.state, max peak out.peak), out.val.work)

private theorem visit_paid (s t : Bool × State k n × Fin (body.depth + 1)) (work : Nat)
    (h : body.visit ctx s = some (t, work)) : work ≤ Price.eval body.cost (extent n ctx.base) := by
  rcases s with ⟨_ | _, s, peak⟩
  · contradiction
  · exact Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd (Option.some.inj h)).symm)
      (body.run ctx s).property

/-- Exhaustion is an ordinary loop exit. The body's control decisions
    need no termination proof beyond the explicit visit count. -/
def scan (limit : Limit) (s : State k n) : Pass k n body.depth :=
  let (out, work) := Traversal.run (body.visit ctx) (true, s, 0) 2 (limit.count n ctx.base)
  ⟨out.2.1, work, out.2.2⟩

theorem scan_paid (limit : Limit) (s : State k n) :
    (body.scan ctx limit s).work ≤ 2 + Price.eval body.cost (extent n ctx.base) * limit.bound.eval (extent n ctx.base) :=
  Nat.le_trans (Traversal.paid (body.visit_paid ctx) (true, s, 0) 2 (limit.count n ctx.base))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (limit.paid ..)) _)

theorem scan_empty (limit : Limit) (s : State k n) (empty : limit.count n ctx.base = 0) :
    body.scan ctx limit s = ⟨s, 2, 0⟩ := by
  simp [scan, empty, Traversal.run]

theorem scan_break (limit : Limit) (s : State k n) (positive : 0 < limit.count n ctx.base)
    (stop : (body.run ctx s).val.next = none) :
    let out := body.run ctx s
    body.scan ctx limit s = ⟨out.val.state, 2 + out.val.work, out.peak⟩ := by
  obtain ⟨left, eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have done (t : State k n) (p : Fin (body.depth + 1)) : body.visit ctx (false, t, p) = none := rfl
  simp only [scan, eq, Traversal.run, visit, stop, Option.isSome_none]
  rw [Traversal.stopped (done _ _)]
  simp
  exact Fin.ext (Nat.zero_max _)

def scanCost (limit : Limit) (body : Path bounded k m Cost) : Cost :=
  .add (.lit 2) (.mul body.cost limit.bound)

/-- Only the scan consumes the inner decisions. Its final state goes to
    the enclosing path, whose own decision controls the enclosing loop. -/
def nested (limit : Limit) (body rest : Path bounded k m Cost) : Path bounded k m Cost :=
  ⟨.add (body.scanCost limit) rest.cost, max body.depth rest.depth, fun ctx s =>
    let result := body.scan ctx limit s
    let out := charge result.work (rest.run ctx result.state)
      (ceiling := (Cost.add (body.scanCost limit) rest.cost).eval (extent _ ctx.base))
      (Nat.add_le_add_right (body.scan_paid ctx limit s) _)
    ⟨out.val, out.property, maxPeak result.peak out.peak⟩⟩

theorem nested_rejoin (limit : Limit) (body rest : Path bounded k m Cost) (s : State k n) :
    let path := nested limit body rest
    let result := body.scan ctx limit s
    let out := (rest.run ctx result.state).val
    path.cost.eval (extent n ctx.base) =
      2 + body.cost.eval (extent n ctx.base) * limit.bound.eval (extent n ctx.base) +
      rest.cost.eval (extent n ctx.base) ∧
    (path.run ctx s).val = { out with work := result.work + out.work } :=
  ⟨rfl, rfl⟩

end Path

/-- The proof attached to a scan may use a different price from the
    uniform visit bound. Both execute the same bounded traversal. -/
structure Scan (k : Nat) where
  cost : Cost
  depth : Nat
  run : {n : Nat} → Scope bounded [] n → State k n → Pass k n depth
  paid : ∀ {n} (ctx : Scope bounded [] n) (s : State k n),
    (run ctx s).work ≤ cost.eval (extent n ctx.base)

def Scan.uniform (limit : Limit) (path : Path bounded k [] Cost) : Scan k where
  cost := path.scanCost limit
  depth := path.depth
  run ctx := path.scan ctx limit
  paid ctx := path.scan_paid ctx limit

def Scan.once (path : Path bounded k [] Cost) : Scan k where
  cost := path.cost
  depth := path.depth
  run ctx s :=
    let out := path.run ctx s
    ⟨out.val.state, out.val.work, out.peak⟩
  paid ctx s := (path.run ctx s).property

/-- Entry for a scan on the destination alone. The borrower retains
    its spare capacity and starts without any checked positions. -/
def Scan.onDestination (scan : Scan k) (spare : Nat) (s : State k n) : Pass k n scan.depth :=
  scan.run ⟨[], fun i => Fin.elim0 i, spare⟩ s

theorem Scan.onDestination_paid (scan : Scan k) (spare : Nat) (s : State k n) :
    (scan.onDestination spare s).work ≤ scan.cost.eval n := by
  simpa [onDestination, extent] using scan.paid ⟨[], fun i => Fin.elim0 i, spare⟩ s

end V.Borrow.Indexed

namespace V.Borrow

def Tail.bounded {k : Nat} {room r : Bool} (scan : Indexed.Scan k)
    (rest : Tail k room r) : Tail k room r :=
  Tail.withIndexedPass scan.cost scan.depth scan.onDestination scan.onDestination_paid rest

end V.Borrow
