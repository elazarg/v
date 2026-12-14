import V.LinearResponsive
import V.LinearArrayLoan

namespace V.Linear.Code
open Owned

variable {k j : Nat} {A B C : Type} [Footprint A] [Footprint B] [Footprint C]
  [Tagged A] [Tagged B] [Tagged C] {a b c d : Port}

namespace Responsive

theorem skip : (Code.skip (k := k) (A := A)).Responsive :=
  fun _ _ _ => ⟨_, fun _ _ => rfl⟩

theorem absurd : (Code.absurd (k := k) (A := A)).Responsive :=
  fun _ x => x.elim

theorem borrowGrowing {r : Bool} (p : Borrow.Program j r) (args : Vector (Operand k) j)
    (price : Time k) (sound : ∀ n xs, p.bound.eval n ≤ price.eval n xs) :
    (Code.borrowGrowing p args price sound).Responsive := by
  intro xs x s
  obtain ⟨u, run, need, _⟩ :=
    borrowGrowing_receipt p args price sound xs x s (fun _ => .ok ()) rfl
  refine ⟨u, fun gate allow => ?_⟩
  have pass := allow _ (Nat.le_of_eq need.symm)
  exact Eq.trans (by simp only [Code.borrowGrowing]; erw [pass]) run

end Responsive

/-- Both implementations meet one entry requirement. The shared flow
    also fixes what the client must reserve for its continuation. -/
structure PortableAt (f g : Code k A B) (r : Form k) : Prop where
  same : f.flow = g.flow
  left : f.Ready r
  right : g.Ready r

/-- The original all-space relation is the zero-allowance case. -/
def Portable (f g : Code k A B) : Prop := PortableAt f g (.const 0)

namespace PortableAt

variable {f g : Code k A B} {r t : Form k}

theorem allSpace (h : PortableAt f g r) (zero : ∀ c xs, r.eval c xs = 0) : Portable f g :=
  ⟨h.same, fun xs x s _ => h.left xs x s (by simp [zero]),
    fun xs x s _ => h.right xs x s (by simp [zero])⟩

theorem refl (h : f.Ready r) : PortableAt f f r := ⟨rfl, h, h⟩

theorem link {spec : Interface j} {p q : Body j a b} {req : Form j}
    (hp : spec.Conforms p) (hq : spec.Conforms q) (published : req ∈ spec.progress)
    (args : Vector (Operand k) j) :
    PortableAt (spec.link p hp.accepts args) (spec.link q hq.accepts args) (req.pass args) :=
  ⟨spec.substitute p q hp.accepts hq.accepts args,
    (hp.ready req published).link hp.accepts args, (hq.ready req published).link hq.accepts args⟩

/-- A wrapper may itself be a provider. Check its public receipt
    bounds and allowance once, then reuse them at the next boundary. -/
theorem publish {p q : Body k a b} (h : PortableAt p q r) {spec : Interface k}
    (ok : spec.Accepts a b p.flow)
    (space : ∀ cap ∈ spec.progress, ∀ c xs, r.eval c xs ≤ cap.eval c xs) :
    spec.Conforms p ∧ spec.Conforms q :=
  ⟨⟨ok, fun cap hc => h.left.weaken (space cap hc)⟩,
   ⟨h.same ▸ ok, fun cap hc => h.right.weaken (space cap hc)⟩⟩

/-- Even if the actual retained cells differ, the same public growth
    bound pays for the next stage in both clients. -/
theorem seq {p q : Code k B C} (h : PortableAt f g r) (next : PortableAt p q t) :
    PortableAt (f.seq p) (g.seq q) (r.thenSpace (fun _ => f.flow.summary.growth) t) :=
  ⟨by simp only [Code.seq, h.same, next.same], h.left.seq next.left,
    by rw [h.same]; exact h.right.seq next.right⟩

theorem branch {p q : Code k A C} {u v : Code k B C} (h : PortableAt p q r)
    (other : PortableAt u v t) : PortableAt (p.branch u) (q.branch v) (r.join t) :=
  ⟨by simp only [Code.branch, h.same, other.same], h.left.branch other.left,
    h.right.branch other.right⟩

theorem charge (h : PortableAt f g r) (frames : Nat) (cost : Nat := 1) :
    PortableAt (f.charge frames cost) (g.charge frames cost) r :=
  ⟨congrArg (fun flow : Flow k => flow.charge frames cost) h.same,
    h.left.charge frames cost, h.right.charge frames cost⟩

theorem withArgs {p q : Code j A B} {req : Form j} (h : PortableAt p q req)
    (args : Vector (Operand k) j) :
    PortableAt (p.withArgs args) (q.withArgs args) (req.pass args) :=
  ⟨congrArg (fun flow : Flow j => flow.pass args) h.same,
    h.left.withArgs args, h.right.withArgs args⟩

theorem call {p q : Code j A B} {req : Form j} (h : PortableAt p q req)
    (args : Vector (Operand k) j) : PortableAt (p.call args) (q.call args) (req.pass args) :=
  (h.withArgs args).charge 1

theorem first {p q : Body k a b} (h : PortableAt p q r) :
    PortableAt (Code.first (c := c) p) (Code.first (c := c) q) r := by
  refine ⟨?_, h.left.first, h.right.first⟩
  simp only [Code.first, WithResult.discard, WithResult.first, WithResult.ofBody, h.same]

theorem second {p q : Body k a b} (h : PortableAt p q r) :
    PortableAt (Code.second (c := c) p) (Code.second (c := c) q) r := by
  refine ⟨?_, h.left.second, h.right.second⟩
  simp only [Code.second, WithResult.discard, WithResult.second, WithResult.ofBody, h.same]

theorem paired {p p' : Body k a c} {q q' : Body k b d}
    (hp : PortableAt p p' r) (hq : PortableAt q q' t) :
    PortableAt (Code.paired p q) (Code.paired p' q')
      (r.thenSpace (fun _ => (Code.first (c := b) p).flow.summary.growth) t) := by
  have ordered := (hp.first (c := b)).seq (hq.second (c := c))
  exact ⟨by simp only [Code.paired, hp.same, hq.same],
    ordered.left.of_run (run_paired p q), ordered.right.of_run (run_paired p' q')⟩

theorem together {p p' : Body k a c} {q q' : Body k b d}
    (hp : PortableAt p p' r) (hq : PortableAt q q' t) :
    PortableAt (Code.together p q) (Code.together p' q')
      (r.thenSpace (fun _ => (Code.first (c := b) p).flow.summary.growth) t) := by
  have ordered := (hp.first (c := b)).seq (hq.second (c := c))
  refine ⟨?_, ordered.left.of_run (run_together p q), ordered.right.of_run (run_together p' q')⟩
  unfold Code.together
  simp only [(hp.paired hq).same, ordered.same, apply_ite Code.flow]

end PortableAt

namespace Portable

variable {f g : Code k A B}

theorem atZero (h : Portable f g) : PortableAt f g (.const 0) := h
theorem same (h : Portable f g) : f.flow = g.flow := h.atZero.same
theorem left (h : Portable f g) : f.Responsive := fun xs x s => h.atZero.left xs x s (by simp)
theorem right (h : Portable f g) : g.Responsive := fun xs x s => h.atZero.right xs x s (by simp)

theorem refl (h : f.Responsive) : Portable f f := PortableAt.refl (.ofResponsive h)

theorem link {spec : Interface j} {p q : Body j a b}
    (hp : p.Responsive) (hq : q.Responsive)
    (acceptsP : spec.Accepts a b p.flow) (acceptsQ : spec.Accepts a b q.flow)
    (args : Vector (Operand k) j) :
    Portable (spec.link p acceptsP args) (spec.link q acceptsQ args) :=
  ⟨spec.substitute p q acceptsP acceptsQ args,
    .ofResponsive (hp.link acceptsP args), .ofResponsive (hq.link acceptsQ args)⟩

theorem seq {p p' : Code k A B} {q q' : Code k B C} (hp : Portable p p') (hq : Portable q q') :
    Portable (p.seq q) (p'.seq q') :=
  by simpa [Portable] using hp.atZero.seq hq.atZero

theorem branch {p p' : Code k A C} {q q' : Code k B C} (hp : Portable p p') (hq : Portable q q') :
    Portable (p.branch q) (p'.branch q') :=
  (hp.atZero.branch hq.atZero).allSpace (by
    have z : (Form.const (k := k) 0).join (.const 0) = .const 0 := by
      simp [Form.join, Form.const, Vector.ext_iff]
    simp [z])

theorem charge {p q : Code k A B} (h : Portable p q) (frames : Nat) (cost : Nat := 1) :
    Portable (p.charge frames cost) (q.charge frames cost) :=
  h.atZero.charge frames cost

theorem withArgs {p q : Code j A B} (h : Portable p q) (args : Vector (Operand k) j) :
    Portable (p.withArgs args) (q.withArgs args) :=
  (h.atZero.withArgs args).allSpace (by simp)

theorem call {p q : Code j A B} (h : Portable p q) (args : Vector (Operand k) j) :
    Portable (p.call args) (q.call args) :=
  (h.atZero.call args).allSpace (by simp)

theorem first {p q : Body k a b} (h : Portable p q) :
    Portable (Code.first (c := c) p) (Code.first (c := c) q) :=
  h.atZero.first

theorem second {p q : Body k a b} (h : Portable p q) :
    Portable (Code.second (c := c) p) (Code.second (c := c) q) :=
  h.atZero.second

theorem paired {p p' : Body k a c} {q q' : Body k b d} (hp : Portable p p') (hq : Portable q q') :
    Portable (Code.paired p q) (Code.paired p' q') :=
  by simpa [Portable] using hp.atZero.paired hq.atZero

theorem together {p p' : Body k a c} {q q' : Body k b d} (hp : Portable p p') (hq : Portable q q') :
    Portable (Code.together p q) (Code.together p' q') :=
  by simpa [Portable] using hp.atZero.together hq.atZero

end Portable
end V.Linear.Code
