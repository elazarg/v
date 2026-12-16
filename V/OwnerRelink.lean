import V.ScanClient
import V.LinearLoan
import V.Pool

namespace V.Linear.Code
open Owned

variable {k : Nat} {A B C : Type} [Footprint A] [Footprint B] [Footprint C]
  [Tagged A] [Tagged B] [Tagged C]

/-- Observe just the returned owner. A receipt may have a different
    grant, debit or refund even when the entire returned value agrees. -/
def output (f : Code k A B) (xs : Vector Word k) (x : A) (s : Nat) : Except String B :=
  (f.run xs x s (fun _ => .ok ())).map (fun u => u.val.out)

theorem output_seq (f : Code k A B) (g : Code k B C) (xs : Vector Word k) (x : A) (s : Nat) :
    (f.seq g).output xs x s = (do
      let mid ← f.output xs x s
      g.output xs mid (cells x + s - cells mid)) := by
  dsimp only [output, seq]
  cases h : f.run xs x s (fun _ => .ok ()) with
  | error => rfl
  | ok u =>
    simp only [bind, Except.bind, runNext, Except.map]
    cases g.run xs u.val.out (cells x + s - cells u.val.out) (fun _ => .ok ()) <;> rfl

/-- Strengthen resource portability with equality of the entire typed
    output, including nested sums and products. -/
structure Preserves (f g : Code k A B) (req : Form k) : Prop extends PortableAt f g req where
  data : ∀ xs x s, f.output xs x s = g.output xs x s

namespace Preserves

variable {f g : Code k A B} {req t : Form k}

theorem refl (ready : f.Ready req) : Preserves f f req :=
  ⟨.refl ready, fun _ _ _ => rfl⟩

theorem seq {u v : Code k B C} (h : Preserves f g req) (next : Preserves u v t) :
    Preserves (f.seq u) (g.seq v) (req.thenSpace (fun _ => f.flow.summary.growth) t) := by
  refine ⟨h.toPortableAt.seq next.toPortableAt, fun xs x s => ?_⟩
  simp only [output_seq, h.data, next.data]

private theorem output_branch (u : Code k A C) (v : Code k B C) (xs : Vector Word k)
    (x : A ⊕ B) (s : Nat) :
    (u.branch v).output xs x s =
      Sum.elim (fun a => u.output xs a s) (fun b => v.output xs b s) x := by
  cases x with
  | inl a =>
    dsimp only [output, Code.branch, Sum.elim]
    cases u.run xs a s (fun _ => .ok ()) <;> rfl
  | inr b =>
    dsimp only [output, Code.branch, Sum.elim]
    cases v.run xs b s (fun _ => .ok ()) <;> rfl

theorem branch {p q : Code k A C} {u v : Code k B C}
    (yes : Preserves p q req) (no : Preserves u v t) :
    Preserves (p.branch u) (q.branch v) (req.join t) := by
  refine ⟨yes.toPortableAt.branch no.toPortableAt, fun xs x s => ?_⟩
  simp only [output_branch, yes.data, no.data]

private theorem output_charge (n cost : Nat) (xs : Vector Word k) (x : A) (s : Nat) :
    (f.charge n cost).output xs x s = f.output xs x s := by
  simp only [output, Code.charge, bind, Except.bind]
  cases f.run xs x s (fun _ => .ok ()) <;> rfl

theorem charge (h : Preserves f g req) (n : Nat) (cost : Nat := 1) :
    Preserves (f.charge n cost) (g.charge n cost) req := by
  refine ⟨h.toPortableAt.charge n cost, fun xs x s => ?_⟩
  rw [output_charge, output_charge, h.data]

private theorem output_args {j : Nat} (args : Vector (Operand j) k) (xs : Vector Word j)
    (x : A) (s : Nat) :
    (f.withArgs args).output xs x s = f.output (args.map (Operand.read xs)) x s := by
  dsimp only [output, Code.withArgs]
  cases f.run (args.map (Operand.read xs)) x s (fun _ => .ok ()) <;> rfl

theorem call {j : Nat} (h : Preserves f g req) (args : Vector (Operand j) k) :
    Preserves (f.call args) (g.call args) (req.pass args) := by
  refine ⟨h.toPortableAt.call args, fun xs x s => ?_⟩
  rw [Code.call, Code.call, output_charge, output_charge, output_args, output_args, h.data]

variable {a b c : Port} {p q : Body k a b}

private theorem output_first (xs : Vector Word k) (x : (Port.pair a c).El) (s : Nat) :
    (Code.first (c := c) p).output xs x s =
      (p.output xs x.1 s).map (fun y => (y, x.2)) := by
  simp only [output, Code.first, WithResult.discard, WithResult.first, WithResult.ofBody]
  cases p.run xs x.1 s (fun _ => .ok ()) <;> rfl

private theorem output_second (xs : Vector Word k) (x : (Port.pair c a).El) (s : Nat) :
    (Code.second (c := c) p).output xs x s =
      (p.output xs x.2 s).map (fun y => (x.1, y)) := by
  simp only [output, Code.second, WithResult.discard, WithResult.second, WithResult.ofBody]
  cases p.run xs x.2 s (fun _ => .ok ()) <;> rfl

theorem first (h : Preserves p q req) :
    Preserves (Code.first (c := c) p) (Code.first q) req := by
  refine ⟨h.toPortableAt.first, fun xs x s => ?_⟩
  rw [output_first, output_first, h.data]

theorem second (h : Preserves p q req) :
    Preserves (Code.second (c := c) p) (Code.second q) req := by
  refine ⟨h.toPortableAt.second, fun xs x s => ?_⟩
  rw [output_second, output_second, h.data]

private theorem checked {xs : Vector Word k} {x : A} {s : Nat}
    {u} (run : f.runChecked xs x s (fun _ _ => .ok ()) = .ok u) :
    f.output xs x s = .ok u.val.out := by
  unfold runChecked at run
  unfold output
  cases h : f.run xs x s (fun _ => .ok ()) <;> rw [h] at run
  · contradiction
  · cases run; rfl

/-- A common storage allowance and a single gate covering the original
    estimate admit both runs. The result includes the realized owner,
    even if the two preflight requests or actual expenditures differ. -/
theorem funded (h : Preserves f g req) (xs : Vector Word k) (x : A) (s : Nat)
    (space : req.eval (cells x - 1) xs ≤ s) (check : Nat → Nat → Except String Unit)
    (allow : ∀ n, n ≤ (f.estimate xs x).grant.eval (cells x - 1) xs →
      check n (f.estimate xs x).depth = .ok ()) :
    ∃ u v, f.runChecked xs x s check = .ok u ∧ g.runChecked xs x s check = .ok v ∧
      u.val.out = v.val.out ∧ f.flow.Covers xs v.val ∧ (f.estimate xs x).Covers xs v.val := by
  obtain ⟨u, hu⟩ := h.left.funded xs x s space
  obtain ⟨v, hv⟩ := h.right.funded xs x s space
  have eq := h.toPortableAt.estimate xs x
  have also := allow
  rw [eq] at also
  refine ⟨u, v, hu check fun n le => allow n (Nat.le_trans le u.property.2.1),
    hv check fun n le => also n (Nat.le_trans le v.property.2.1), ?_,
    h.same.symm ▸ v.property.1, eq.symm ▸ v.property.2⟩
  have left := checked (hu (fun _ _ => .ok ()) (fun _ _ => rfl))
  have right := checked (hv (fun _ _ => .ok ()) (fun _ _ => rfl))
  exact Except.ok.inj (left.symm.trans ((h.data xs x s).trans right))

end Preserves
end V.Linear.Code

namespace V.Relink.Tails
open Borrow Linear Linear.Code

variable {k j : Nat} {r : Bool} {p q : Tail j false r}

theorem quote (h : Tails p q) (n : Nat) (words : Vector Word j) :
    q.quote n words ≤ p.bound.eval n :=
  Nat.le_trans (q.quote_le _ _) (h.price n)

/-- Publish one length-only envelope for both loans. Reusing a tighter
    argument-specific quote for the old body would need another proof. -/
theorem loan (h : Tails p q) (args : Vector (Operand k) j) (price : Time k)
    (paid : ∀ n xs, p.bound.eval n ≤ price.eval n xs) :
    Preserves
      (fixedLoan p args price (fun n xs => Nat.le_trans (p.quote_le _ _) (paid n xs))).deliver
      (fixedLoan q args price (fun n xs => Nat.le_trans (h.quote _ _) (paid n xs))).deliver
      (.const 0) := by
  refine ⟨⟨fixedLoan_flow p args price
    (fun n xs => Nat.le_trans (p.quote_le _ _) (paid n xs))
    (fun n xs => Nat.le_trans (h.quote _ _) (paid n xs)) h.depth,
    .ofResponsive (fixedLoan_responsive _ _ _ _).deliver,
    .ofResponsive (fixedLoan_responsive _ _ _ _).deliver⟩, fun xs buf space => ?_⟩
  obtain ⟨ret, out, _⟩ := h.same buf (args.map (Operand.read xs)) (by simp)
  unfold output
  erw [fixedLoan_delivers, fixedLoan_delivers]
  simp only [ret, out]

theorem discard (h : Tails p q) (args : Vector (Operand k) j) (price : Time k)
    (paid : ∀ n xs, p.bound.eval n ≤ price.eval n xs) :
    Preserves
      (borrowFixed p args price (fun n xs => Nat.le_trans (p.quote_le _ _) (paid n xs)))
      (borrowFixed q args price (fun n xs => Nat.le_trans (h.quote _ _) (paid n xs)))
      (.const 0) := by
  have common := h.loan args price paid
  refine ⟨⟨common.same, .ofResponsive (Responsive.borrowFixed _ _ _ _),
    .ofResponsive (Responsive.borrowFixed _ _ _ _)⟩, fun xs buf space => ?_⟩
  obtain ⟨u, hu, eu, _⟩ := borrowFixed_receipt p args price
    (fun n xs => Nat.le_trans (p.quote_le _ _) (paid n xs)) xs buf space (fun _ => .ok ()) rfl
  obtain ⟨v, hv, ev, _⟩ := borrowFixed_receipt q args price
    (fun n xs => Nat.le_trans (h.quote _ _) (paid n xs)) xs buf space (fun _ => .ok ()) rfl
  unfold output
  erw [hu, hv]
  exact congrArg Except.ok (eu.trans ((h.same buf (args.map (Operand.read xs)) (by simp)).2.1.trans ev.symm))

theorem into {a b : Tail j false true} (h : Tails a b)
    (args : Vector (Operand k) j) (price : Time k)
    (paid : ∀ n xs, a.bound.eval n ≤ price.eval n xs)
    {dest : Port} {body : Body (k+1) .array dest} {req : Form (k+1)} (ready : body.Ready req) :
    let old := borrowFixedInto a args price (fun n xs => Nat.le_trans (a.quote_le _ _) (paid n xs)) body
    let new := borrowFixedInto b args price (fun n xs => Nat.le_trans (h.quote _ _) (paid n xs)) body
    let step := fixedLoan a args price (fun n xs => Nat.le_trans (a.quote_le _ _) (paid n xs))
    let allowance := (Form.const 0).thenSpace (fun _ => step.flow.summary.growth)
      (req.pass (prices wordLimit))
    Preserves old new allowance :=
  (h.loan args price paid).seq (.refl ready.receive)

end V.Relink.Tails

namespace V.Pool.State

/-- Use the actual pool preflight gate on an extracted owner. Both runs
    receive the original arguments and space. Their typed results agree. -/
theorem same_call {pool : Pool} (s : State pool) {k : Nat} {a b : Linear.Port}
    {pat : Linear.Pattern a} (taken : Linear.Pattern.Taken s.store pat)
    {f g : Linear.Body k a b} {req : Linear.Form k} (h : Linear.Code.Preserves f g req)
    (xs : Vector Word k) (reads : Nat)
    (space : req.eval (Owned.cells taken.value - 1) xs ≤ pool.cells - s.store.cells)
    (steps : reads + (f.estimate xs taken.value).grant.eval (Owned.cells taken.value - 1) xs ≤ s.free)
    (frames : (f.estimate xs taken.value).depth ≤ pool.frames) :
    let free := pool.cells - s.store.cells
    let check := fun n depth => s.preflightCall (reads + n) depth
    ∃ u v, f.runChecked xs taken.value free check = .ok u ∧
      g.runChecked xs taken.value free check = .ok v ∧ u.val.out = v.val.out ∧
      f.flow.Covers xs v.val ∧ (f.estimate xs taken.value).Covers xs v.val :=
  h.funded xs taken.value _ space _ (s.preflight_funded steps frames)

end V.Pool.State
