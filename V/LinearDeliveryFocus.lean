import V.LinearDelivery

namespace V.Linear.Code
open Owned

variable {k : Nat} {a c : Port} {R : Type}

-- Intermediate products have the same tags as an ordinary pair of owners.
local instance [Tagged A] [Tagged B] : Tagged (A × B) :=
  ⟨fun x => .pair (tags x.1) (tags x.2), fun _ _ => 0⟩

private def frameFirst {B : Type} [Footprint B] [Tagged B]
    (f : Code k a.El B) (h : f.Responsive) :
    {g : Code k (Port.pair a c).El (B × c.El) // g.Responsive} := by
  refine ⟨⟨focusFlow (fun p => p.pair .same) f.flow, fun args pair space gate => do
    let ⟨r, hr⟩ ← f.run args pair.1 space gate
    return framed (a := a) (c := c) (p := .pair a c) (Q := B × c.El)
      r hr pair.2 pair (r.out, pair.2) rfl rfl rfl rfl (fun p => p.pair .same)
      (fun _ rel => rel.pair Path.same_rel)⟩, ?_⟩
  intro xs pair s
  obtain ⟨u, run⟩ := h xs pair.1 s
  apply Exists.intro
  intro gate allow
  dsimp only
  rw [run gate]
  · rfl
  · exact allow

private def frameSecond {B : Type} [Footprint B] [Tagged B]
    (f : Code k a.El B) (h : f.Responsive) :
    {g : Code k (Port.pair c a).El (c.El × B) // g.Responsive} := by
  refine ⟨⟨focusFlow (Path.same.pair ·) f.flow, fun args pair space gate => do
    let ⟨r, hr⟩ ← f.run args pair.2 space gate
    return framed (a := a) (c := c) (p := .pair c a) (Q := c.El × B)
      r hr pair.1 pair (pair.1, r.out)
      (Nat.add_comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _) (Path.same.pair ·)
      (fun _ rel => Path.same_rel.pair rel)⟩, ?_⟩
  intro xs pair s
  obtain ⟨u, run⟩ := h xs pair.2 s
  apply Exists.intro
  intro gate allow
  dsimp only
  rw [run gate]
  · rfl
  · exact allow

private def restoreFirst :
    {g : Code k (Delivery a.El R × c.El) (Delivery (Port.pair a c).El R) // g.Responsive} :=
  rearrange 2 false fun
    | (.inl x, y) => ⟨.inl ⟨(x.owner, y), x.value⟩, rfl, rfl, 0, by decide,
        fun _ => distribute_rel false 0 (tags x.owner) (tags y)⟩
    | (.inr (.inl x), y) => ⟨.inr (.inl (x, y)), rfl, rfl, 1, by decide,
        fun _ => distribute_rel false 1 (tags x) (tags y)⟩
    | (.inr (.inr z), _) => z.elim

private def restoreSecond :
    {g : Code k (c.El × Delivery a.El R) (Delivery (Port.pair c a).El R) // g.Responsive} :=
  rearrange 2 true fun
    | (x, .inl y) => ⟨.inl ⟨(x, y.owner), y.value⟩, rfl, rfl, 0, by decide,
        fun _ => distribute_rel true 0 (tags y.owner) (tags x)⟩
    | (x, .inr (.inl y)) => ⟨.inr (.inl (x, y)), rfl, rfl, 1, by decide,
        fun _ => distribute_rel true 1 (tags y) (tags x)⟩
    | (_, .inr (.inr z)) => z.elim

/-- Charge each projection before entering the selected loan. Restore
    every sibling inside the live outcome before the continuation runs. -/
def focusDelivery (input : Port) (f : Code k input.El (Delivery input.El R)) (h : f.Responsive) :
    List Bool → (a : Port) → Except String {g : Code k a.El (Delivery a.El R) // g.Responsive} :=
  focusLoan input (F := fun p => {g : Code k p.El (Delivery p.El R) // g.Responsive}) ⟨f, h⟩
    (fun _ y sub =>
      let g := frameFirst (c := y) sub.val sub.property
      ⟨_, (g.property.seq restoreFirst.property).charge 0⟩)
    (fun x _ sub =>
      let g := frameSecond (c := x) sub.val sub.property
      ⟨_, (g.property.seq restoreSecond.property).charge 0⟩)

end V.Linear.Code
