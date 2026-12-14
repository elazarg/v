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

/-- Two implementations can use the very same client proof. They must
    both make progress, but may spend different amounts and return
    different owners or even take different exits. -/
structure Portable (f g : Code k A B) : Prop where
  same : f.flow = g.flow
  left : f.Responsive
  right : g.Responsive

namespace Portable

theorem refl {f : Code k A B} (h : f.Responsive) : Portable f f := ⟨rfl, h, h⟩

theorem link {spec : Interface j} {p q : Body j a b}
    (hp : p.Responsive) (hq : q.Responsive)
    (acceptsP : spec.Accepts a b p.flow) (acceptsQ : spec.Accepts a b q.flow)
    (args : Vector (Operand k) j) :
    Portable (spec.link p acceptsP args) (spec.link q acceptsQ args) :=
  ⟨spec.substitute p q acceptsP acceptsQ args, hp.link acceptsP args, hq.link acceptsQ args⟩

theorem seq {p p' : Code k A B} {q q' : Code k B C} (hp : Portable p p') (hq : Portable q q') :
    Portable (p.seq q) (p'.seq q') :=
  ⟨by simp only [Code.seq, hp.same, hq.same], hp.left.seq hq.left, hp.right.seq hq.right⟩

theorem branch {p p' : Code k A C} {q q' : Code k B C} (hp : Portable p p') (hq : Portable q q') :
    Portable (p.branch q) (p'.branch q') :=
  ⟨by simp only [Code.branch, hp.same, hq.same], hp.left.branch hq.left, hp.right.branch hq.right⟩

theorem charge {p q : Code k A B} (h : Portable p q) (frames : Nat) (cost : Nat := 1) :
    Portable (p.charge frames cost) (q.charge frames cost) :=
  ⟨congrArg (fun f : Flow k => f.charge frames cost) h.same,
    h.left.charge frames cost, h.right.charge frames cost⟩

theorem withArgs {p q : Code j A B} (h : Portable p q) (args : Vector (Operand k) j) :
    Portable (p.withArgs args) (q.withArgs args) :=
  ⟨congrArg (fun f : Flow j => f.pass args) h.same, h.left.withArgs args, h.right.withArgs args⟩

theorem call {p q : Code j A B} (h : Portable p q) (args : Vector (Operand k) j) :
    Portable (p.call args) (q.call args) :=
  (h.withArgs args).charge 1

theorem first {p q : Body k a b} (h : Portable p q) :
    Portable (Code.first (c := c) p) (Code.first (c := c) q) := by
  refine ⟨?_, h.left.first, h.right.first⟩
  simp only [Code.first, WithResult.discard, WithResult.first, WithResult.ofBody, h.same]

theorem second {p q : Body k a b} (h : Portable p q) :
    Portable (Code.second (c := c) p) (Code.second (c := c) q) := by
  refine ⟨?_, h.left.second, h.right.second⟩
  simp only [Code.second, WithResult.discard, WithResult.second, WithResult.ofBody, h.same]

theorem paired {p p' : Body k a c} {q q' : Body k b d} (hp : Portable p p') (hq : Portable q q') :
    Portable (Code.paired p q) (Code.paired p' q') := by
  refine ⟨?_, hp.left.paired hq.left, hp.right.paired hq.right⟩
  simp only [Code.paired, hp.same, hq.same]

theorem together {p p' : Body k a c} {q q' : Body k b d} (hp : Portable p p') (hq : Portable q q') :
    Portable (Code.together p q) (Code.together p' q') := by
  refine ⟨?_, hp.left.together hq.left, hp.right.together hq.right⟩
  have splitEq := (hp.paired hq).same
  have seqEq := ((hp.first (c := b)).seq (hq.second (c := c))).same
  unfold Code.together
  simp only [splitEq, seqEq, apply_ite Code.flow]

end Portable
end V.Linear.Code
