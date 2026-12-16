import V.Scan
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

/-- A visit commits its edits and charges its work even if it breaks.
    The scope supplies the positions visible on this iteration. -/
def visit {len : Nat} (scope : Fin len → Scope bounded m n) (test : Nat)
    (acc : Bool × Pass k n body.depth) (i : Fin len) : Bool × Pass k n body.depth :=
  let out := body.run (scope i) acc.2.state
  (out.val.next.isNone,
    ⟨out.val.state, acc.2.work + (test + out.val.work), max acc.2.peak out.peak⟩)

/-- Repeats freeze their scope. Counted loops extend it with a fresh
    cursor. Both consume the innermost decision and retain peak depth. -/
def traverse {len : Nat} (scope : Fin len → Scope bounded m n) (setup test : Nat)
    (s : State k n) : Pass k n body.depth :=
  (V.Scan.run false Prod.fst (body.visit scope test) (false, ⟨s, setup, 0⟩) len).2

theorem traverse_paid {len : Nat} (scope : Fin len → Scope bounded m n)
    (setup test : Nat) (s : State k n) (bound : Nat)
    (ok : ∀ i, Price.eval body.cost (extent n (scope i).base) ≤ bound) :
    (body.traverse scope setup test s).work ≤ setup + len * (test + bound) := by
  have h := V.Scan.work_le false Prod.fst (body.visit scope test) (fun x => x.2.work)
    (test + bound) (fun acc _ i => Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.le_trans (body.run (scope i) acc.2.state).property (ok i)) _) _)
    (false, ⟨s, setup, 0⟩) len
  rw [Nat.min_self] at h
  exact h

def scan (limit : Limit) (s : State k n) : Pass k n body.depth :=
  body.traverse (fun _ : Fin (limit.count n ctx.base) => ctx) 2 0 s

theorem scan_paid (limit : Limit) (s : State k n) :
    (body.scan ctx limit s).work ≤
      2 + Price.eval body.cost (extent n ctx.base) * limit.bound.eval (extent n ctx.base) := by
  have h := body.traverse_paid (fun _ : Fin (limit.count n ctx.base) => ctx) 2 0 s
    (Price.eval body.cost (extent n ctx.base)) (fun _ => Nat.le_refl _)
  rw [Nat.zero_add, Nat.mul_comm] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ (limit.paid ..)) _)

theorem scan_empty (limit : Limit) (s : State k n) (empty : limit.count n ctx.base = 0) :
    body.scan ctx limit s = ⟨s, 2, 0⟩ := by
  simp [scan, traverse, empty, V.Scan.run, V.Scan.walk]

theorem scan_break (limit : Limit) (s : State k n) (positive : 0 < limit.count n ctx.base)
    (stop : (body.run ctx s).val.next = none) :
    let out := body.run ctx s
    body.scan ctx limit s = ⟨out.val.state, 2 + out.val.work, out.peak⟩ := by
  unfold scan traverse
  rw [V.Scan.first false positive rfl (by simp [visit, stop])]
  simp [visit]
  exact Fin.ext (Nat.zero_max _)

def scanCost (limit : Limit) (body : Path bounded k m Cost) : Cost :=
  .add (.lit 2) (.mul body.cost limit.bound)

end Path

/-- The proof attached to a scan may use a different price from the
    uniform visit bound. Both execute the same bounded traversal. -/
structure Scan (k : Nat) (m : List Domain := []) where
  cost : Cost
  depth : Nat
  run : {n : Nat} → Scope bounded m n → State k n → Pass k n depth
  paid : ∀ {n} (ctx : Scope bounded m n) (s : State k n),
    (run ctx s).work ≤ cost.eval (extent n ctx.base)

variable {k n : Nat} {m : List Domain}

def Scan.uniform (limit : Limit) (path : Path bounded k m Cost) : Scan k m where
  cost := path.scanCost limit
  depth := path.depth
  run ctx := path.scan ctx limit
  paid ctx := path.scan_paid ctx limit

def Scan.once (path : Path bounded k m Cost) : Scan k m where
  cost := path.cost
  depth := path.depth
  run ctx s :=
    let out := path.run ctx s
    ⟨out.val.state, out.val.work, out.peak⟩
  paid ctx s := (path.run ctx s).property

/-- A scan returns to its initial scope, leaving the next decision to
    the continuation. A fixed call can also use a constant price here. -/
def Scan.thenPath {α : Type} [Price α] (scan : Scan k m) (rest : Path bounded k m α)
    (bound : α) (paid : ∀ size, scan.cost.eval size + Price.eval rest.cost size ≤ Price.eval bound size) :
    Path bounded k m α :=
  ⟨bound, max scan.depth rest.depth, fun ctx s =>
    let sub := scan.run ctx s
    let out := rest.run ctx sub.state
    ⟨{ out.val with work := sub.work + out.val.work },
     Nat.le_trans (Nat.add_le_add (scan.paid ctx s) out.property) (paid _),
     maxPeak sub.peak out.peak⟩⟩

def Scan.before (scan : Scan k m) (rest : Path bounded k m Cost) : Path bounded k m Cost :=
  scan.thenPath rest (.add scan.cost rest.cost) (fun _ => Nat.le_refl _)

namespace Path

def nested (limit : Limit) (body rest : Path bounded k m Cost) : Path bounded k m Cost :=
  (Scan.uniform limit body).before rest

variable (ctx : Scope bounded m n)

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
