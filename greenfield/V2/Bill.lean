import V2.Check
import V2.Replace

/-! Public, size-indexed resource ceilings for owning procedures. -/
namespace V2.Named
open Static Store

/-- The public price includes the full advertised allowance at each
nested call. A replacement never has to match a private discount. -/
def Bill.cached {i : Account α} {j : Account β} (p : Block i j) : Bill :=
  ⟨p.portable.growth, p.portable.plan.invoke⟩

def Bill.describe (b : Bill) : String :=
  s!"steps<=s+({b.offer.steps}) cells<=2*s+{b.offer.cells.peak} " ++
  s!"frames<={b.offer.frames.peak} n=s+{b.growth}"

def Bill.covers (a b : Bill) : Bool :=
  decide (a.growth ≤ b.growth ∧ a.offer.cells.peak ≤ b.offer.cells.peak ∧
    a.offer.frames.peak ≤ b.offer.frames.peak) &&
  (Modules.Replacement.aligned a.offer.steps b.offer.steps ||
    [0,1,2,4,8].any (Loan.Compare.verify a.offer.steps b.offer.steps))

theorem Bill.refines {a b : Bill} (ok : a.covers b = true) :
    a.allowance.Le b.allowance := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at ok
  obtain ⟨⟨g,c,f⟩, prices⟩ := ok
  have price : ∀ m, a.offer.steps.eval m ≤ b.offer.steps.eval m := by
    rcases prices with same | proof
    · exact Modules.Replacement.aligned_sound same
    · obtain ⟨_,_,cert⟩ := List.any_eq_true.mp proof
      exact Loan.Compare.verify_sound cert
  refine ⟨g, fun n => ?_⟩
  have := price n
  simp only [allowance, Offer.atSize, Usage.Le, Demand.Le, Demand.ofGate]
  omega

theorem Bill.dispatch {i : Account α} {j : Account β} (p : Block i j) {b : Bill}
    (env : Providers) (ok : (Bill.cached p).covers b = true) :
    (costOf (.call (p.link env))).Le b.allowance := by
  refine Allowance.Le.trans ?_ (Bill.refines ok)
  have net := offer_net (.call (p.link env))
  have fits : (costOf (.call (p.link env))).Le p.portable.invoke := (p.priced env).invoke
  refine ⟨fits.1, fun n => ?_⟩
  obtain ⟨step, cell, frame⟩ := fits.2 n
  exact ⟨step, ⟨cell.1, Int.le_trans net.1 (Int.ofNat_le.mpr cell.1)⟩, ⟨frame.1, net.2⟩⟩

theorem Bill.covers_sound {a b : Bill} (ok : a.covers b = true) (n : Nat) :
    a.growth ≤ b.growth ∧ (a.budget n).steps ≤ (b.budget n).steps ∧
    (a.budget n).cells ≤ (b.budget n).cells ∧ (a.budget n).frames ≤ (b.budget n).frames := by
  have h := Bill.refines ok
  have g := h.1
  have c := (h.2 0).2.1.1
  have f := (h.2 0).2.2.1
  have price : ∀ m, a.offer.steps.eval m ≤ b.offer.steps.eval m := fun m => (h.2 m).1.1
  have steps := Nat.le_trans (price (n+a.growth)) (b.offer.steps.mono (Nat.add_le_add_left g n))
  exact ⟨g, Nat.add_le_add_left steps n, Nat.add_le_add_left c (2*n), f⟩

theorem Bill.refl (b : Bill) : b.covers b = true := by
  simp [covers]

open Scalar.Parse (Parser pop accept expect amount)

def Bill.parse : Parser (Option Bill) := do
  unless ← accept "budget" do return none
  expect "steps"
  expect "s"
  expect "+"
  let steps ← Loan.Elab.ceiling
  expect "cells"
  expect "2"
  expect "*"
  expect "s"
  expect "+"
  let cells ← amount
  expect "frames"
  let frames ← amount
  expect "growth"
  let growth ← amount
  return some ⟨growth,steps,⟨cells,0⟩,⟨frames,0⟩⟩

end V2.Named
