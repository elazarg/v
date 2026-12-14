import V.Descent

namespace V.Borrow.Indexed

/-- Tree walks carry a cursor and a proof of progress on each successor.
    An explicitly bounded visit needs only a checked address. -/
structure Rule where
  Base : Nat → Type
  Binding : {n : Nat} → Base n → Type
  Resume : {n : Nat} → Base n → Type

def tree (dir : Direction) : Rule where
  Base := Fin
  Binding := Successor dir
  Resume := Successor dir

def bounded : Rule where
  Base _ := Unit
  Binding {n} _ := Fin n
  Resume _ := Unit

structure Scope (r : Rule) (m n : Nat) where
  base : r.Base n
  bindings : Fin m → r.Binding base

structure Probe (r : Rule) (k : Nat) where
  cost : Nat
  check : {n : Nat} → (base : r.Base n) → Vector Word k → Option (r.Binding base)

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
structure Path (r : Rule) (k m : Nat) (α : Type := Nat) [Price α] where
  cost : α
  run : {n : Nat} → (ctx : Scope r m n) → State k n →
    {out : Decision k n (r.Resume ctx.base) // out.work ≤ Price.eval cost n}

namespace Path

variable {r : Rule} {k m n : Nat}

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
    charge op.cost (rest.run ctx (op.run ctx s)) (Nat.le_of_eq (Price.eval_prepend ..).symm)⟩

private theorem left (c : Nat) (a b : α) (n : Nat) :
    c + Price.eval a n ≤ Price.eval (Price.prepend c (Price.join a b)) n := by
  rw [Price.eval_prepend]
  exact Nat.add_le_add_left (Price.le_join_left ..) _

private theorem right (c : Nat) (a b : α) (n : Nat) :
    c + Price.eval b n ≤ Price.eval (Price.prepend c (Price.join a b)) n := by
  rw [Price.eval_prepend]
  exact Nat.add_le_add_left (Price.le_join_right ..) _

def branch (test : Vector Word k → Word) (cost : Nat) (yes no : Path r k m α) : Path r k m α :=
  ⟨Price.prepend (cost + 1) (Price.join yes.cost no.cost), fun ctx s =>
    if (test s.vars).val != 0 then
      charge (cost + 1) (yes.run ctx s) (left ..)
    else
      charge (cost + 1) (no.run ctx s) (right ..)⟩

/-- Enter an outer continuation from a successful probe. The path keeps
    its original price and sees precisely the addresses it was checked with. -/
def weaken (tail : Path r k m α) : Path r k (m+1) α :=
  ⟨tail.cost, fun ctx => tail.run ⟨ctx.base, fun i => ctx.bindings i.succ⟩⟩

theorem weaken_run (tail : Path r k m α) (ctx : Scope r m n) (j : r.Binding ctx.base)
    (s : State k n) :
    tail.weaken.run ⟨ctx.base, Fin.cases j ctx.bindings⟩ s = tail.run ctx s := by
  simp [weaken, Fin.cases_succ]

def probe (candidate : Probe r k) (yes : Path r k (m+1) α) (no : Path r k m α) : Path r k m α :=
  ⟨Price.prepend (candidate.cost + 1) (Price.join yes.cost no.cost), fun ctx s =>
    match candidate.check ctx.base s.vars with
    | none => charge (candidate.cost + 1) (no.run ctx s) (right ..)
    | some j =>
      let extended : Scope r (m+1) _ := ⟨ctx.base, Fin.cases j ctx.bindings⟩
      charge (candidate.cost + 1) (yes.run extended s) (left ..)⟩

/-- After either arm edits the state, a shared tail runs once in the
    original scope. The bound includes the more expensive arm plus a
    single copy of the tail price. Only the chosen arm pays at runtime. -/
theorem probe_rejoin (p : Probe r k)
    (hit : Action k (Scope r (m+1))) (miss : Action k (Scope r m))
    (tail : Path r k m) (ctx : Scope r m n) (s : State k n) :
    let path := probe p (step hit tail.weaken) (step miss tail)
    let arm := match p.check ctx.base s.vars with
      | some j => (hit.run ⟨ctx.base, Fin.cases j ctx.bindings⟩ s, hit.cost)
      | none => (miss.run ctx s, miss.cost)
    let out := (tail.run ctx arm.1).val
    path.cost = p.cost + 1 + (max hit.cost miss.cost + tail.cost) ∧
    (path.run ctx s).val = { out with work := p.cost + 1 + (arm.2 + out.work) } := by
  constructor
  · change p.cost + 1 + max (hit.cost + tail.cost) (miss.cost + tail.cost) = _
    simp
  · cases h : p.check ctx.base s.vars <;> simp [probe, step, h, charge, weaken_run]

def close {dir : Direction} (path : Path (tree dir) k 0) : Walk dir k :=
  ⟨path.cost, fun i s => path.run ⟨i, Fin.elim0⟩ s⟩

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
    (h : body.visit ctx s = some (t, work)) : work ≤ Price.eval body.cost n := by
  rcases s with ⟨_ | _, s⟩
  · contradiction
  · exact Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd (Option.some.inj h)).symm)
      (body.run ctx s).property

/-- Exhaustion is an ordinary loop exit. The body's control decisions
    need no termination proof beyond the explicit visit count. -/
def scan (limit : Cost) (s : State k n) : State k n × Nat :=
  let (out, work) := Traversal.run (body.visit ctx) (true, s) 2 (limit.eval n)
  (out.2, work)

theorem scan_paid (limit : Cost) (s : State k n) :
    (body.scan ctx limit s).2 ≤ 2 + Price.eval body.cost n * limit.eval n :=
  Traversal.paid (body.visit_paid ctx) (true, s) 2 (limit.eval n)

theorem scan_empty (limit : Cost) (s : State k n) (empty : limit.eval n = 0) :
    body.scan ctx limit s = (s, 2) := by
  simp [scan, empty, Traversal.run]

theorem scan_break (limit : Cost) (s : State k n) (positive : 0 < limit.eval n)
    (stop : (body.run ctx s).val.next = none) :
    let out := (body.run ctx s).val
    body.scan ctx limit s = (out.state, 2 + out.work) := by
  obtain ⟨left, eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have done (t : State k n) : body.visit ctx (false, t) = none := rfl
  simp only [scan, eq, Traversal.run, visit, stop, Option.isSome_none]
  rw [Traversal.stopped (done _)]

def scanCost (limit : Cost) (body : Path bounded k m Cost) : Cost :=
  .add (.lit 2) (.mul body.cost limit)

/-- Only the scan consumes the inner decisions. Its final state goes to
    the enclosing path, whose own decision controls the enclosing loop. -/
def nested (limit : Cost) (body rest : Path bounded k m Cost) : Path bounded k m Cost :=
  ⟨.add (body.scanCost limit) rest.cost, fun ctx s =>
    let result := body.scan ctx limit s
    charge result.2 (rest.run ctx result.1) (Nat.add_le_add_right (body.scan_paid ctx limit s) _)⟩

theorem nested_rejoin (limit : Cost) (body rest : Path bounded k m Cost) (s : State k n) :
    let path := nested limit body rest
    let result := body.scan ctx limit s
    let out := (rest.run ctx result.1).val
    path.cost.eval n = 2 + body.cost.eval n * limit.eval n + rest.cost.eval n ∧
    (path.run ctx s).val = { out with work := result.2 + out.work } :=
  ⟨rfl, rfl⟩

end Path
end V.Borrow.Indexed

namespace V.Borrow

def Tail.bounded {k : Nat} {room r : Bool} (limit : Cost)
    (body : Indexed.Path Indexed.bounded k 0 Cost) (rest : Tail k room r) : Tail k room r :=
  Tail.withIndices (body.scanCost limit)
    (body.scan ⟨(), Fin.elim0⟩ limit) (body.scan_paid ⟨(), Fin.elim0⟩ limit) rest

end V.Borrow
