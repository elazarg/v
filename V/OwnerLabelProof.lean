import V.OwnerLabels
import V.OwnerPattern

namespace V.Linear.Pattern

/-- Evaluate a route directly on a typed owner. Even a private payload
    containing pairs cannot be inspected without first opening the sum. -/
def project : (p : Port) → p.El → List Bool → Option Asset
  | p, x, [] => some (Asset.ofOwner p x)
  | .pair l _, x, false :: rest => project l x.1 rest
  | .pair _ r, x, true :: rest => project r x.2 rest
  | _, _, _ :: _ => none

private def layout : {p : Port} → Pattern p → OwnShape
  | _, .leaf name => .name name
  | _, .pair l r => .pair l.layout r.layout

private theorem checked {p : Port} {pat : Pattern p} {shape : OwnShape}
    {use : Use} (ok : checkAs use p shape = .ok pat) : pat.layout = shape := by
  induction shape generalizing p use with
  | name n =>
    cases p <;> cases use <;> simp [checkAs] at ok <;> subst pat <;> rfl
  | pair l r ih jh =>
    cases p <;> simp [checkAs] at ok
    rename_i a b
    cases hl : checkAs use.child a l <;> simp [hl, Bind.bind, Except.bind] at ok
    cases hr : checkAs use.child b r <;> simp [hr, Functor.map, Except.map] at ok
    subst pat
    simp [layout, ih hl, jh hr]

private theorem lookup {p : Port} (pat : Pattern p) (x : p.El) (label : String) :
    match pat.layout.route label with
    | none => (pat.bindings x).lookup label = none
    | some path => ∃ value, project p x path = some value ∧
        (pat.bindings x).lookup label = some value := by
  induction pat with
  | leaf name =>
    by_cases h : name = label
    · subst name; simp [layout, OwnShape.route, bindings, project]
    · simp [layout, OwnShape.route, bindings, h, Ne.symm h]
  | pair l r ih jh =>
    specialize ih x.1
    specialize jh x.2
    simp only [layout, OwnShape.route, bindings, List.lookup_append]
    cases hl : l.layout.route label <;> simp only [hl] at ih
    · cases hr : r.layout.route label <;> simp [hr, ih, project] at jh ⊢
      all_goals assumption
    · obtain ⟨v, hv, found⟩ := ih
      exact ⟨v, hv, by rw [found]; rfl⟩

/-- For every input, resolving a source label selects exactly the asset
    with that name in the flattened binding list, including named subproducts. -/
theorem route_lookup {p : Port} {pat : Pattern p} {shape : OwnShape}
    {use : Use} (ok : checkAs use p shape = .ok pat) (x : p.El) (label : String) :
    match shape.route label with
    | none => (pat.bindings x).lookup label = none
    | some path => ∃ value, project p x path = some value ∧
        (pat.bindings x).lookup label = some value := by
  rw [← checked ok]
  exact lookup pat x label

end V.Linear.Pattern
