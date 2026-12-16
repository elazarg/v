import V2.LocalPrice

/-!
# Static admission

At each sequence and loop boundary, compare the ordinary demand with
the amortized demand after accounting for incoming potential. This lets
a caller combine an inexpensive early edit with linear repeated appends.
-/
namespace V2

namespace Static
open Store

def Block.quote (p : Block unitSize unitSize) : Usage :=
  if p.weight ≤ 65536 then ((LocalPrice.infer p.code).cost 0).direct
  else p.plan.atSize p.growth

def Block.check (p : Block unitSize unitSize) (b : Budget) : Bool := decide (p.quote.Fits b)

theorem Block.quote_sound (p : Block unitSize unitSize) (s : Nat) :
    (p.code.run sem () s).2.Le p.quote := by
  unfold quote
  split
  · exact (LocalPrice.sound p.shape () s 0 (Nat.le_refl _) (Nat.le_refl _)).direct
  · rw [p.correctGrowth, p.correctOffer]
    exact (p.amortized_sound s).trans (offer_sound _ _)

/-- Both branches were included before the concrete free-cell allowance
selected an execution. Every dynamic gate of that execution is funded. -/
theorem Block.check_sound (p : Block unitSize unitSize) (b : Budget) (ok : p.check b = true) :
    p.code.admit sem () b = some (p.code.run sem () b.cells) := by
  have fits : p.quote.Fits b := of_decide_eq_true ok
  exact (Prog.admit_iff Store.valid _ _ _ _).mpr ⟨rfl, fits.mono (p.quote_sound _)⟩

end Static
end V2
