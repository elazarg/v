import V.LinearRouting
import V.OwnerPattern

namespace V.Linear.Code
open Owned

variable {a : Port}

/-- A projection of the value and the corresponding projection of its
    constructor tree. Elaborating them together keeps opaque leaves intact. -/
private structure Projection (a p : Port) where
  get : a.El → p.El
  view : Tags → Tags
  sound : ∀ {v : Valuation} x t, t.Fits v (tags x) → (view t).Fits v (tags (get x))

private abbrev Getter (a : Port) := (p : Port) × Projection a p
private abbrev Slots (a : Port) := List (String × Getter a)

private def binding (x : a.El) (slot : String × Getter a) : Binding :=
  (slot.1, Asset.ofOwner slot.2.1 (slot.2.2.get x))

/-- A slot contributes the cells observed through its own projection. -/
private def weight (x : a.El) (t : Tags) (slot : String × Getter a) : Nat :=
  (slot.2.2.view t).kept (tags (slot.2.2.get x))

/-- Compile paths through structural pairs. A nominal owner is a single
    projection regardless of the shape of its private representation. -/
private def projections : {p : Port} → (pat : Pattern p) → (proj : Projection a p) →
    {slots : Slots a // (∀ x, slots.map (binding x) = pat.bindings (proj.get x)) ∧
      ∀ {v : Valuation} x t, t.Fits v (tags x) →
        (slots.map (weight x t)).sum = (proj.view t).kept (tags (proj.get x))}
  | p, .leaf name, proj => ⟨[(name, ⟨p, proj⟩)], fun _ => rfl, fun _ _ _ => rfl⟩
  | _, .pair l r, proj =>
    let xs := projections l ⟨fun x => (proj.get x).1, fun t => (proj.view t).side false,
      fun x t h => (proj.sound x t h).side false⟩
    let ys := projections r ⟨fun x => (proj.get x).2, fun t => (proj.view t).side true,
      fun x t h => (proj.sound x t h).side true⟩
    ⟨xs.val ++ ys.val, fun x => by rw [List.map_append, xs.property.1, ys.property.1]; rfl,
      fun x t h => by
        rw [List.map_append, List.sum_append, xs.property.2 x t h, ys.property.2 x t h]
        exact (Tags.kept_pair (proj.view t) (tags (proj.get x).1) (tags (proj.get x).2)
          (proj.sound x t h)).symm⟩

private def consume (name : String) : (xs : Slots a) →
    Except String {v : Getter a × Slots a // xs.Perm ((name, v.1) :: v.2)}
  | [] => .error s!"unknown or repeated owner '{name}' in reorder target"
  | (n, get) :: xs => do
    if eq : n = name then return ⟨(get, xs), by subst n; exact .refl _⟩
    let v ← consume name xs
    return ⟨(v.val.1, (n, get) :: v.val.2), (v.property.cons _).trans (.swap _ _ _)⟩

private structure Packing (xs : Slots a) where
  port : Port
  pattern : Pattern port
  pack : Projection a port
  rest : Slots a
  split : ∀ x, (xs.map (binding x)).Perm (pattern.bindings (pack.get x) ++ rest.map (binding x))
  kept : ∀ x t, (xs.map (weight x t)).sum =
    (pack.view t).kept (tags (pack.get x)) + (rest.map (weight x t)).sum

/-- Name lookup happens at elaboration. Only the projections and product
    constructors are needed by the resulting function. -/
private def assemble (xs : Slots a) : OwnShape → Except String (Packing xs)
  | .name name => do
    let ⟨(⟨p, get⟩, rest), h⟩ ← consume name xs
    return ⟨p, .leaf name, get, rest, fun x => h.map (binding x),
      fun x t => Store.sum_perm (h.map (weight x t))⟩
  | .pair l r => do
    let u ← assemble xs l
    let v ← assemble u.rest r
    return ⟨.pair u.port v.port, .pair u.pattern v.pattern, ⟨fun x => (u.pack.get x, v.pack.get x),
        fun t => .pair (u.pack.view t) (v.pack.view t),
        fun x t h => .pair (u.pack.sound x t h) (v.pack.sound x t h)⟩,
      v.rest, fun x => by
        change (xs.map (binding x)).Perm ((u.pattern.bindings (u.pack.get x) ++
          v.pattern.bindings (v.pack.get x)) ++ v.rest.map (binding x))
        rw [List.append_assoc]
        exact (u.split x).trans ((v.split x).append_left _),
      fun x t => by
        rw [u.kept x t, v.kept x t]
        exact (Nat.add_assoc _ _ _).symm⟩

private def permute {k : Nat} {l r s t : Port} (src : Pattern (.pair l r))
    (dst : Pattern (.pair s t)) (pack : Projection (.pair l r) (.pair s t))
    (perm : ∀ x, (src.bindings x).Perm (dst.bindings (pack.get x)))
    (kept : ∀ {v : Valuation} x t, t.Fits v (tags x) →
      t.kept (tags x) = (pack.view t).kept (tags (pack.get x))) :
    Body k (.pair l r) (.pair s t) :=
  ⟨.one ⟨fun _ t => some (pack.view t), 1⟩ { facts.stable := true }, fun _ x _ _ =>
    let y := pack.get x
    have hc : cells y = cells x := by
      simpa only [(src.totals x).2, (dst.totals (pack.get x)).2] using
        Store.sum_perm ((perm x).symm.map (·.2.cells))
    have hh : held y = held x := by
      simpa only [(src.totals x).1, (dst.totals (pack.get x)).1] using
        Store.sum_perm ((perm x).symm.map (·.2.held))
    .ok ⟨⟨y, 0, 0, 0, 0, 0, by simp [hh], by simp [hc], Nat.zero_le _, 0, Nat.zero_le _⟩,
      _, _, List.mem_cons_self,
      (fun {_ _} _ {a} h => ⟨_, rfl, pack.sound x a h, Nat.le_of_eq (kept x a h).symm⟩),
      by simp [Effect.Covers, hc], by simp [Facts.Holds]; rfl⟩⟩

private def measure : Asset → Potential.Stock
  | .buffer b => Potential.stock .array b
  | .linear p x => Potential.stock p x
  | _ => ⟨0,0⟩

private theorem measured {p : Port} (pat : Pattern p) (x : p.El) (get : Potential.Stock → Nat)
    (add : ∀ u v : Potential.Stock, get (u.add v) = get u + get v) :
    ((pat.bindings x).map (fun z => get (measure z.2))).sum = get (Potential.stock p x) := by
  induction pat with
  | @leaf p name =>
    simp only [Pattern.bindings, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    cases p <;> rfl
  | pair l r ih jh =>
    simp only [Pattern.bindings, List.map_append, List.sum_append, ih, jh, Potential.stock, add]

private theorem preserve {a b : Port} (src : Pattern a) (dst : Pattern b) (x : a.El) (y : b.El)
    (perm : (src.bindings x).Perm (dst.bindings y)) : Potential.stock b y = Potential.stock a x := by
  have same (get : Potential.Stock → Nat)
      (add : ∀ u v : Potential.Stock, get (u.add v) = get u + get v) :
      get (Potential.stock b y) = get (Potential.stock a x) := by
    rw [← measured dst y get add, ← measured src x get add]
    exact Store.sum_perm (perm.symm.map _)
  have len := same Potential.Stock.len (fun _ _ => rfl)
  have phi := same Potential.Stock.phi (fun _ _ => rfl)
  exact congr (congrArg Potential.Stock.mk len) phi

def routeOwners (k : Nat) (a : Port) (source target : OwnShape) :
    Except String ((b : Port) × Routing k a b) :=
  match a with
  | .pair l r => do
    unless source.names.Nodup do throw "duplicate owner in reorder source"
    let src ← Pattern.check (.pair l r) source
    let xs := projections src ⟨id, id, fun _ _ h => h⟩
    let ⟨.pair s t, dst, pack, rest, split, kept⟩ ← assemble xs.val target
      | throw "reorder target must be a pair"
    if empty : rest.isEmpty then
      have nil : rest = [] := by simpa using empty
      have perm (x) : (src.bindings x).Perm (dst.bindings (pack.get x)) := by
        simpa [xs.property.1, nil] using split x
      return ⟨.pair s t, ⟨⟨permute src dst pack perm
        (fun x t h => by simpa [xs.property.2 x t h, nil] using kept x t),
        fun _ _ _ => ⟨_, fun _ _ => rfl⟩⟩, by
          intro args x space gate r h
          cases h
          have hc : cells (pack.get x) = cells x := by
            simpa only [(src.totals x).2, (dst.totals (pack.get x)).2] using
              Store.sum_perm ((perm x).symm.map (·.2.cells))
          change Potential.Bound _ _ _ (Potential.stock _ (pack.get x)) _ (cells (pack.get x)) 0 0 0
          rw [preserve src dst x _ (perm x), hc]
          simp [Potential.Bound]⟩⟩
    else throw "reorder target must use every owner"
  | _ => .error "reorder requires a pair of owners"

def reorder (k : Nat) (a : Port) (source target : OwnShape) :
    Except String ((b : Port) × TotalBody k a b) := do
  let ⟨b,r⟩ ← routeOwners k a source target
  return ⟨b,r.val⟩

end V.Linear.Code
