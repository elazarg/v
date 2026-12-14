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

/-- A path makes one decision and discards its local address scope.
    The price covers every branch including the final decision. -/
structure Path (r : Rule) (k m : Nat) where
  cost : Nat
  run : {n : Nat} → (ctx : Scope r m n) → State k n →
    {out : Decision k n (r.Resume ctx.base) // out.work ≤ cost}

namespace Path

variable {r : Rule} {k m n : Nat}

def charge {R : Type} {price ceiling : Nat} (amount : Nat)
    (out : {out : Decision k n R // out.work ≤ price}) (h : amount + price ≤ ceiling) :
    {out : Decision k n R // out.work ≤ ceiling} :=
  ⟨{ out.val with work := amount + out.val.work },
    Nat.le_trans (Nat.add_le_add_left out.property _) h⟩

def stop : Path r k m :=
  ⟨1, fun _ s => ⟨⟨s, none, 1⟩, Nat.le_refl _⟩⟩

def advance (next : {n : Nat} → (ctx : Scope r m n) → r.Resume ctx.base) : Path r k m :=
  ⟨1, fun ctx s => ⟨⟨s, some (next ctx), 1⟩, Nat.le_refl _⟩⟩

def step (op : Action k (Scope r m)) (rest : Path r k m) : Path r k m :=
  ⟨op.cost + rest.cost, fun ctx s =>
    charge op.cost (rest.run ctx (op.run ctx s)) (Nat.le_refl _)⟩

def branch (test : Vector Word k → Word) (cost : Nat) (yes no : Path r k m) : Path r k m :=
  ⟨cost + 1 + max yes.cost no.cost, fun ctx s =>
    if (test s.vars).val != 0 then
      charge (cost + 1) (yes.run ctx s) (Nat.add_le_add_left (Nat.le_max_left ..) _)
    else
      charge (cost + 1) (no.run ctx s) (Nat.add_le_add_left (Nat.le_max_right ..) _)⟩

/-- Enter an outer continuation from a successful probe. The path keeps
    its original price and sees precisely the addresses it was checked with. -/
def weaken (tail : Path r k m) : Path r k (m+1) :=
  ⟨tail.cost, fun ctx => tail.run ⟨ctx.base, fun i => ctx.bindings i.succ⟩⟩

theorem weaken_run (tail : Path r k m) (ctx : Scope r m n) (j : r.Binding ctx.base)
    (s : State k n) :
    tail.weaken.run ⟨ctx.base, Fin.cases j ctx.bindings⟩ s = tail.run ctx s := by
  simp [weaken, Fin.cases_succ]

def probe (candidate : Probe r k) (yes : Path r k (m+1)) (no : Path r k m) : Path r k m :=
  ⟨candidate.cost + 1 + max yes.cost no.cost, fun ctx s =>
    match candidate.check ctx.base s.vars with
    | none => charge (candidate.cost + 1) (no.run ctx s)
        (Nat.add_le_add_left (Nat.le_max_right ..) _)
    | some j =>
      let extended : Scope r (m+1) _ := ⟨ctx.base, Fin.cases j ctx.bindings⟩
      charge (candidate.cost + 1) (yes.run extended s)
        (Nat.add_le_add_left (Nat.le_max_left ..) _)⟩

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
  · simp [probe, step, weaken]
  · cases h : p.check ctx.base s.vars <;> simp [probe, step, h, charge, weaken_run]

def close {dir : Direction} (path : Path (tree dir) k 0) : Walk dir k :=
  ⟨path.cost, fun i s => path.run ⟨i, Fin.elim0⟩ s⟩

variable (body : Path bounded k 0)

/-- The boolean says whether another visit was requested. In particular
    a break commits all edits and pays for the visit that took it. -/
private def visit : Traversal.Step (Bool × State k n)
  | (false, _) => none
  | (true, s) =>
    let out := (body.run ⟨(), Fin.elim0⟩ s).val
    some ((out.next.isSome, out.state), out.work)

private theorem visit_paid (s t : Bool × State k n) (work : Nat)
    (h : body.visit s = some (t, work)) : work ≤ body.cost := by
  rcases s with ⟨_ | _, s⟩
  · contradiction
  · exact Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd (Option.some.inj h)).symm)
      (body.run ⟨(), Fin.elim0⟩ s).property

/-- Exhaustion is an ordinary loop exit. The body's control decisions
    need no termination proof beyond the explicit visit count. -/
def scan (limit : Cost) (s : State k n) : State k n × Nat :=
  let (out, work) := Traversal.run body.visit (true, s) 2 (limit.eval n)
  (out.2, work)

theorem scan_paid (limit : Cost) (s : State k n) :
    (body.scan limit s).2 ≤ 2 + body.cost * limit.eval n :=
  Traversal.paid body.visit_paid (true, s) 2 (limit.eval n)

end Path
end V.Borrow.Indexed

namespace V.Borrow

def Tail.bounded {k : Nat} {room r : Bool} (limit : Cost) (body : Indexed.Path Indexed.bounded k 0)
    (rest : Tail k room r) : Tail k room r :=
  Tail.withIndices (.add (.lit 2) (.mul (.lit body.cost) limit))
    (body.scan limit) (body.scan_paid limit) rest

end V.Borrow
