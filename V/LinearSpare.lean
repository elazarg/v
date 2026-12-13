import V.LinearHint

namespace V.Linear
open Owned

/-- In-place capacity is attached to one leaf. A pending reservation
    witnesses at least its width, available if cancelled. -/
def Tags.freeSlots : Tags → Nat
  | .leaf _ n | .stock n => n
  | _ => 0

theorem Tags.Fits.freeSlots {x y : Tags} (h : x.Fits y) : x.freeSlots ≤ y.freeSlots := by
  cases h <;> simp [Tags.freeSlots, *]

def Tags.component (t : Tags) : List Bool → Tags
  | [] => t
  | b :: bs => (t.side b).component bs

theorem Tags.Fits.component {x y : Tags} (h : x.Fits y) (path : List Bool) :
    (x.component path).Fits (y.component path) := by
  induction path generalizing x y with
  | nil => exact h
  | cons b _ ih => exact ih (h.side b)

/-- A postcondition is checked against every compatible edge. A hole
    matches every exit but supplies zero spare slots. -/
structure SpareProof (flow : Flow k) where
  exitName : Option String
  prefixTags : List Bool
  path : List Bool
  width : Nat
  valid : ∀ edge ∈ flow.edges, ∀ t,
    (edge.1.run .hole).bind (Tags.strip prefixTags) = some t →
      width ≤ (t.component path).freeSlots

namespace SpareProof

variable {A B : Type} [Footprint A] [Footprint B] [Tagged A] [Tagged B]
  {f : Flow k} {x : A} {s : Nat} {r : Receipt x B s} {xs : Vector Word k}

/-- The selected output buffer can be reserved again without copying,
    independently of sibling ownership and free pool storage. -/
theorem sound (cert : SpareProof f) (h : f.Covers xs r) {payload : Tags}
    (returned : tags r.out = payload.prepend cert.prefixTags) {b : Buffer}
    (selected : payload.component cert.path = tags b) :
    cert.width ≤ b.capacity - b.data.size := by
  obtain ⟨p, e, mem, rel, _⟩ := h
  obtain ⟨t, ht, fit, _⟩ := rel .hole
  rw [returned] at fit
  obtain ⟨z, hz, trueOut⟩ := fit.strip cert.prefixTags
  have bound := cert.valid (p,e) mem z (by simp [ht, hz])
  have actual := (trueOut.component cert.path).freeSlots
  rw [selected] at actual
  exact Nat.le_trans bound actual

theorem retry (cert : SpareProof f) (h : f.Covers xs r) {payload : Tags}
    (returned : tags r.out = payload.prepend cert.prefixTags) {b : Buffer}
    (selected : payload.component cert.path = tags b) (n space : Nat) (hn : n ≤ cert.width) :
    (∃ p, ((Owned.reserve n).run b space).out = .inl p) ∧
      ((Owned.reserve n).run b space).peak = 0 ∧ ((Owned.reserve n).run b space).need = 2+n := by
  have := cert.sound h returned selected
  have := b.fits
  have fit : b.data.size + n ≤ b.capacity := by omega
  simp [Owned.reserve, fit]

def pretty (cert : SpareProof f) (owner : String) : String :=
  let label := match cert.exitName with
    | none => "all exits"
    | some tag => s!"on {owner}.{tag}"
  let whereAt := String.intercalate "." (cert.path.map fun b => if b then "second" else "first")
  let loc := if whereAt.isEmpty then "" else " " ++ whereAt
  s!"  {label} verified spare{loc} >= {cert.width}"

def check (flow : Flow k) (exitName : Option String) (bs path : List Bool) (width : Nat) :
    Except String (SpareProof flow) := do
  let supports := fun edge : Path × Effect k =>
    ((edge.1.run .hole).bind (Tags.strip bs)).all fun t => width ≤ (t.component path).freeSlots
  if h : flow.edges.all supports then
    return ⟨exitName, bs, path, width, by
      intro e mem t ht
      have yes := List.all_eq_true.mp h e mem
      simpa [supports, ht] using yes⟩
  else throw s!"cannot prove spare >= {width} for this output component"

end SpareProof
end V.Linear
