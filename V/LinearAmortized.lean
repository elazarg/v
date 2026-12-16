import V.LinearPotentialPrice

namespace V.Linear

-- Reject oversized coefficients before another composition or rendering.
def coefficientBits := 4096

def coefficientFits (n : Nat) : Bool := n.log2 < coefficientBits

def Form.fits (a : Form k) : Bool :=
  coefficientFits a.base && coefficientFits a.cap && a.weights.toArray.all coefficientFits

namespace Potential

variable {k j : Nat} {a b : Port} {f : Body k a b}

def Budget.fits (u : Budget k) : Bool := u.paid.fits && u.width.fits

/-- Check the two coefficients independently. The entry potential already
    accounts for the owner, so neither term may depend on its capacity. -/
def Budget.check (names : List String) (actual : Option (Budget names.length))
    (claim : Option (Expr × Expr)) :
    Except String {cap : Option (Budget names.length) // ∀ u ∈ cap, ∃ t ∈ actual,
      t.paid.dominated u.paid = true ∧ t.width.dominated u.width = true} := do
  let some (paid, width) := claim | return ⟨none, by simp⟩
  let cap : Budget names.length := ⟨← compileCap names paid, ← compileCap names width⟩
  unless cap.paid.cap == 0 && cap.width.cap == 0 do
    throw "amortized steps and slots cannot depend on capacity"
  unless cap.fits do
    throw s!"amortized budget exceeds the {coefficientBits}-bit coefficient limit"
  match h : actual with
  | none => throw "cannot prove amortized budget: missing estimate for an operation or contract call"
  | some t =>
    if ok : t.paid.dominated cap.paid = true ∧ t.width.dominated cap.width = true then
      return ⟨some cap, by
        intro u hu
        cases Option.mem_some_iff.mp hu
        exact ⟨t, h, ok⟩⟩
    else throw s!"cannot prove {cap.pretty names}, inferred {t.pretty names}"

theorem valid_of_check {x : Option (Estimate f)} {u : Budget k}
    (h : ∃ t ∈ x.map Estimate.budget,
      t.paid.dominated u.paid = true ∧ t.width.dominated u.width = true) :
    Valid f u.paid u.width := by
  obtain ⟨t, ht, hp, hw⟩ := h
  cases x with
  | none => contradiction
  | some y =>
    cases Option.mem_some_iff.mp ht
    intro xs a s gate r run
    exact (y.valid _ _ _ _ _ run).weaken
      (Form.eval_le_of_dominated hp _ _) (Form.eval_le_of_dominated hw _ _)

end Potential

namespace Interface
open Potential

variable {a b : Port} {k j : Nat} (d : Interface k) {p : Body k a b}
  (ok : d.Conforms p) (args : Vector (Operand j) k)

/-- Pass only the published forms. The provider supplies a proof about
    the charged body, so the call pays no second dispatch. -/
def linkEstimate : Option (Estimate (a := a) (b := b) (d.link p ok.accepts args)) :=
  match h : d.amortized with
  | none => none
  | some u =>
    let x : Estimate p := ⟨u.paid, u.width, ok.amortized_ok u h⟩
    some ((x.withArgs args).transfer (by
      intro xs owner s gate
      rw [d.run_link]
      simp only [Code.withArgs]
      cases p.run (args.map (Operand.read xs)) owner s gate <;> rfl))

theorem linkEstimate_budget :
    (d.linkEstimate ok args).map Estimate.budget = d.amortized.map (·.pass args) := by
  unfold linkEstimate
  split <;> rename_i h <;> (conv => rhs; rw [h]) <;> rfl

end Interface
end V.Linear
