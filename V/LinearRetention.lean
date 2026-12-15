import V.Linear

namespace V.Linear
open Owned

/-- Observe each exposed array. Starting with a hole at a choice avoids
    enumerating private variants or expanding a shared declaration graph. -/
private def Port.buffers : Port → Tags
  | .array => .leaf 0 0
  | .pair l r => .pair l.buffers r.buffers
  | _ => .hole

private theorem Port.observed (p : Port) (v : Valuation) (x : p.El) :
    p.buffers.Fits v (tags x) ∧ p.buffers.kept (tags x) ≤ cells x := by
  induction p with
  | array => exact ⟨.leaf (Nat.zero_le _), Nat.le_refl _⟩
  | pair l r hl hr =>
    exact ⟨.pair (hl x.1).1 (hr x.2).1, Nat.add_le_add (hl x.1).2 (hr x.2).2⟩
  | _ => exact ⟨.hole, Nat.zero_le _⟩

/-- A covered result has no unaccounted-for storage on its active path. -/
private def Tags.covered : Tags → Bool
  | .hole | .stock _ => false
  | .leaf _ _ => true
  | .pair l r => l.covered && r.covered
  | .tag _ t => t.covered

private theorem Port.covered_cells (p : Port) {v : Valuation} (x : p.El) {t : Tags}
    (fit : t.Fits v (tags x)) (h : t.covered) : cells x = t.kept (tags x) := by
  induction p generalizing t with
  | array =>
    change t.Fits v (.leaf (1 + x.capacity) (x.capacity - x.data.size)) at fit
    cases fit with
    | hole | spare _ => contradiction
    | leaf _ => rfl
  | pending =>
    change t.Fits v (.stock (.lit (held x - 1))) at fit
    cases fit <;> contradiction
  | walk | cell | sink =>
    change t.Fits v .hole at fit
    cases fit
    contradiction
  | void => exact Empty.elim x
  | pair l r hl hr =>
    change t.Fits v (.pair (tags x.1) (tags x.2)) at fit
    cases fit with
    | hole => contradiction
    | pair fl fr =>
      obtain ⟨cl, cr⟩ := Bool.and_eq_true_iff.mp h
      exact congr (congrArg Nat.add (hl x.1 fl cl)) (hr x.2 fr cr)
  | choice _ _ l r hl hr =>
    cases x with
    | inl a =>
      change t.Fits v (.tag false (tags a)) at fit
      cases fit with
      | hole => contradiction
      | tag f => exact hl a f h
    | inr a =>
      change t.Fits v (.tag true (tags a)) at fit
      cases fit with
      | hole => contradiction
      | tag f => exact hr a f h

def Path.noGrowth (p : Path) (a : Port) : Bool :=
  (p.run a.buffers).any Tags.covered

/-- This test proves an aggregate inequality, even across permutation,
    dropping a buffer or exchanging buffers inside a scratch block. -/
theorem Path.Rel.noGrowth {xs : Vector Word k} {p : Path} {a b : Port} {x : a.El} {y : b.El}
    (rel : p.Rel xs (tags x) (tags y)) (ok : p.noGrowth a) : cells y ≤ cells x := by
  obtain ⟨input, bound⟩ := a.observed (valuation xs) x
  obtain ⟨t, ht, fit, le⟩ := rel.identity input
  have complete : t.covered := by simpa [Path.noGrowth, ht] using ok
  rw [b.covered_cells y fit complete]
  exact Nat.le_trans le bound

private def retained (a : Port) (p : Path) (e : Effect k) : Effect k :=
  { e with growth := if p.noGrowth a then .const 0 else e.growth }

/-- Refine only the residual storage bound. The peak and the gate are
    unchanged. Unknown components retain the original growth estimate. -/
def Code.reclaim {a b : Port} (body : Body k a b) : Body k a b :=
  ⟨⟨body.flow.edges.map fun (p,e) => (p, retained a p e)⟩, fun xs x s gate => do
    let ⟨r, h⟩ ← body.run xs x s gate
    return ⟨r, by
      obtain ⟨p,e,mem,rel,bounds,facts⟩ := h
      refine ⟨p, retained a p e, List.mem_map.mpr ⟨_,mem,rfl⟩, rel, ?_, facts⟩
      obtain ⟨grant, debit, peak, growth, depth⟩ := bounds
      refine ⟨grant, debit, peak, ?_, depth⟩
      by_cases ok : p.noGrowth a
      · simpa [retained, ok] using rel.noGrowth (a := a) (b := b) (x := x) (y := r.out) ok
      · simpa [retained, ok] using growth⟩⟩

end V.Linear
