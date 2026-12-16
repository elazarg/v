import V.LinearPotential

namespace V.Linear.Potential
open Owned

variable {k : Nat} {a b : Port} {f : Body k a b}

/-- Forget the state-dependent quantities only at the pricing boundary.
    The next linked caller still receives the unprojected estimate. -/
structure Price (k : Nat) where
  time : Time k
  peak : Time k
  growth : Form k

def Estimate.budget (x : Estimate f) : Budget k := ⟨x.paid, x.width⟩

def Budget.price (x : Budget k) : Price k :=
  ⟨.ofForm (Form.capacity.add x.paid),
    .ofForm ((Form.capacity.scale 2).add (x.width.scale 3)),
    Form.capacity.add (x.width.scale 2)⟩

def Estimate.price (x : Estimate f) := x.budget.price

/-- Keep the ordinary summary if the extra bound offers no improvement.
    Otherwise both bounds hold, even when their coefficients cross. -/
def alternative (e : Option (Estimate f)) :
    { cap : Option (Form k) // ∀ u ∈ cap, ∀ xs owner s gate r, f.run xs owner s gate = .ok r →
      r.val.need ≤ u.eval (cells owner - 1) xs } :=
  match e with
  | none => ⟨none, by simp⟩
  | some x =>
    let old := f.flow.summary.grant
    let cap := Form.capacity.add x.paid
    if (old.head :: old.tail).all (fun t => t.dominated (.ofForm cap)) then
      ⟨none, by simp⟩
    else
      ⟨some cap, by
        intro u hu xs owner s gate r run
        cases Option.mem_some_iff.mp hu
        have need := (x.valid _ _ _ _ _ run).1
        have := stock_le a owner
        have := x.paid.mono xs (Nat.zero_le (cells owner - 1))
        simp only [cap, Form.eval_add, Form.eval_capacity]
        omega⟩

namespace Price

/-- Compare the four components separately. Keep all paths, frame bounds
    and branch facts, including any more precise existing component. -/
private def prefer (old : Upper k) (t : Time k) : Upper k :=
  if (old.head :: old.tail).any (Time.dominated t) then .single t else old

def tighten (p : Price k) (e : Effect k) : Effect k :=
  { e with
    grant := prefer e.grant p.time
    debit := if p.time.dominated e.debit then p.time else e.debit
    peak := prefer e.peak p.peak
    growth := if p.growth.dominated e.growth then p.growth else e.growth }

private theorem both {α : Type} (test : Bool) (a b : α) (P : α → Prop) (ha : P a) (hb : P b) :
    P (if test then a else b) := by cases test <;> assumption

private theorem adequate {x : Estimate f} {owner : a.El} {s : Nat} {xs : Vector Word k}
    {r : Receipt owner b.El s} {e : Effect k} (old : e.Covers xs r)
    (valid : Bound (x.paid.eval 0 xs) (x.width.eval 0 xs)
      (stock a owner) (stock b r.out) (cells owner) (cells r.out) r.need r.give r.peak) :
    (x.price.tighten e).Covers xs r := by
  have := stock_le a owner
  have := x.paid.mono xs (Nat.zero_le (cells owner - 1))
  have := x.width.mono xs (Nat.zero_le (cells owner - 1))
  unfold Bound at valid
  simp only [Effect.Covers, tighten, prefer, Estimate.price, Budget.price, Estimate.budget] at old ⊢
  refine ⟨?_, ?_, ?_, ?_, old.2.2.2.2⟩
  · refine both _ _ _ (fun t : Upper k => r.need ≤ t.eval (cells owner - 1) xs) ?_ old.1
    simp
    omega
  · refine both _ _ _ (fun t : Time k => r.need ≤ r.give + t.eval (cells owner - 1) xs) ?_ old.2.1
    simp
    omega
  · refine both _ _ _ (fun t : Upper k => r.peak ≤ t.eval (cells owner - 1) xs) ?_ old.2.2.1
    simp
    omega
  · refine both _ _ _ (fun t : Form k => cells r.out ≤ cells owner + t.eval (cells owner - 1) xs)
      ?_ old.2.2.2.1
    simp
    omega

def refineFlow (p : Price k) (flow : Flow k) : Flow k :=
  ⟨flow.edges.map fun (path,e) => (path, p.tighten e)⟩

end Price

namespace Estimate

/-- There is one execution. Only the proof attached to its receipt changes. -/
def reprice (x : Estimate f) : Body k a b :=
  ⟨x.price.refineFlow f.flow, fun xs owner s gate =>
    match h : f.run xs owner s gate with
    | .error msg => .error msg
    | .ok r => .ok ⟨r.val, by
      obtain ⟨path, e, mem, rel, old, facts⟩ := r.property
      exact ⟨path, x.price.tighten e, List.mem_map.mpr ⟨_, mem, rfl⟩, rel,
        Price.adequate (x := x) old (x.valid _ _ _ _ _ h), facts⟩⟩⟩

theorem same_run (x : Estimate f) (xs : Vector Word k) (owner : a.El) (s : Nat)
    (gate : Nat → Except String Unit) :
    (x.reprice.run xs owner s gate).map Subtype.val = (f.run xs owner s gate).map Subtype.val := by
  simp only [reprice]
  split <;> simp_all [Except.map]

end Estimate
end V.Linear.Potential
