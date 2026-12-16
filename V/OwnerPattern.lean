import V.Allocator

namespace V.Linear
open Owned

/-- A pool binding must expose exactly the product structure of the public
    type. A named sum, including an opaque wrapper around a pair, is one leaf. -/
inductive Pattern : Port → Type where
  | leaf (name : String) : Pattern p
  | pair (left : Pattern a) (right : Pattern b) : Pattern (.pair a b)

namespace Pattern

/-- Handles and permutations must expose every product. Local names
    partition the owner at any depth below the root. Naming a whole
    component hides all its descendants from the current layout. -/
inductive Use where
  | handles
  | slots
  | component

def Use.child : Use → Use
  | .handles => .handles
  | .slots | .component => .component

def checkAs (use : Use) : (p : Port) → OwnShape → Except String (Pattern p)
  | .pair a b, .pair x y =>
    return .pair (← checkAs use.child a x) (← checkAs use.child b y)
  | .pair .., .name n =>
    match use with
    | .component => .ok (.leaf n)
    | _ => .error s!"expected a pair of owner handles, found '{n}'"
  | p, .pair .. => .error s!"expected a single handle for '{p.name}', found a pair"
  | _, .name name => .ok (.leaf name)

abbrev check := checkAs .handles

private def checkDistinct (side : String) (shape : OwnShape) : Except String Unit := do
  let mut seen : Std.HashSet String := {}
  for name in shape.names do
    if seen.contains name then throw s!"duplicate {side} owner '{name}'"
    seen := seen.insert name

/-- Check every call independently of the live store. An output can reuse
    an input name because the transfer consumes all inputs before binding
    any outputs. Each side must have distinct names even in an untaken arm. -/
def checkCall (input output : Port) (source dest : OwnShape) : Except String Unit := do
  let _ ← check input source
  let _ ← check output dest
  checkDistinct "input" source
  checkDistinct "output" dest

/-- Flatten only structural products. A handle for a nominal type keeps
    its original tag and private value. -/
def bindings : {p : Port} → Pattern p → p.El → List Binding
  | p, .leaf name, x => [(name, Asset.ofOwner p x)]
  | _, .pair l r, x => l.bindings x.1 ++ r.bindings x.2

/-- The footprint of a group of handles is the sum over its leaves. -/
theorem totals {p : Port} (pat : Pattern p) (x : p.El) :
    ((pat.bindings x).map (·.2.held)).sum = held x ∧
    ((pat.bindings x).map (·.2.cells)).sum = cells x := by
  induction pat with
  | leaf => simp [bindings]
  | pair l r ih jh =>
    simp only [bindings, List.map_append, List.sum_append, (ih x.1).1, (ih x.1).2,
      (jh x.2).1, (jh x.2).2]
    exact ⟨rfl, rfl⟩

private def extract (asset : Asset) (p : Port) :
    Except String {v : p.El // asset = Asset.ofOwner p v} :=
  match asset with
  | .buffer b =>
    if h : Port.array = p then .ok (by subst p; exact ⟨b, rfl⟩)
    else .error s!"expected '{p.name}', found 'array'"
  | .linear q v =>
    if h : q = p then by
      subst p
      cases q
      · exact .error "a bare array must use its buffer handle"
      all_goals exact .ok ⟨v, rfl⟩
    else .error s!"expected '{p.name}', found '{q.name}'"
  | _ => .error s!"expected an owner of type '{p.name}'"

/-- Each lookup consumes its leaf before the next lookup. A repeated name
    cannot supply the same owner twice, even inside a nested product. -/
structure Taken (s : Store) {p : Port} (pat : Pattern p) where
  value : p.El
  rest : Store
  split : s.live.Perm (pat.bindings value ++ rest.live)

def take : {p : Port} → (pat : Pattern p) → (s : Store) → Except String (Taken s pat)
  | p, .leaf name, s => do
    let t ← s.take name
    let ⟨v, hv⟩ ← extract t.asset p
    return ⟨v, t.rest, by simpa [bindings, hv] using t.split⟩
  | _, .pair l r, s => do
    let x ← l.take s
    let y ← r.take x.rest
    return ⟨(x.value, y.value), y.rest, by
      change s.live.Perm ((l.bindings x.value ++ r.bindings y.value) ++ y.rest.live)
      rw [List.append_assoc]
      exact x.split.trans (y.split.append_left _)⟩

/-- Installation is atomic. Name conflicts reject the whole output and
    the residual store is preserved in its original order. -/
private def install (s : Store) (xs : List Binding) :
    Except String {out : Store // out.live = xs ++ s.live} :=
  match xs with
  | [] => .ok ⟨s, rfl⟩
  | (name, asset) :: tail => do
    let ⟨rest, h⟩ ← install s tail
    if fresh : rest.Fresh name then
      return ⟨rest.put name asset fresh, by simp [Store.put, h]⟩
    else throw s!"handle '{name}' is already live"

def put {p : Port} (pat : Pattern p) (s : Store) (x : p.El) :
    Except String {out : Store // out.live = pat.bindings x ++ s.live} :=
  install s (pat.bindings x)

/-- The destination names do not depend on any result or private payload. -/
def names : {p : Port} → Pattern p → List String
  | _, .leaf name => [name]
  | _, .pair l r => l.names ++ r.names

theorem binding_names {p : Port} (pat : Pattern p) (x : p.El) :
    (pat.bindings x).map Prod.fst = pat.names := by
  induction pat with
  | leaf => rfl
  | pair l r ih jh => simp [bindings, names, ih, jh]

private theorem install_fresh (s : Store) (xs : List Binding)
    (h : ((xs ++ s.live).map Prod.fst).Nodup) : ∃ out, install s xs = .ok out := by
  induction xs with
  | nil => exact ⟨_, rfl⟩
  | cons head tail ih =>
    rcases head with ⟨name, asset⟩
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at h
    obtain ⟨⟨rest, hr⟩, ok⟩ := ih h.2
    have fresh : rest.Fresh name := by rw [Store.Fresh, hr]; exact h.1
    simp [install, ok, fresh, bind, Except.bind, pure, Except.pure]

/-- A single freshness check suffices for every possible exit of a provider. -/
theorem put_iff {p : Port} (pat : Pattern p) (s : Store) (x : p.El) :
    (∃ next, pat.put s x = .ok next) ↔ (pat.names ++ s.live.map Prod.fst).Nodup := by
  rw [← pat.binding_names x, ← List.map_append]
  constructor
  · rintro ⟨⟨out, installed⟩, _⟩
    rw [← installed]
    exact out.unique
  · exact install_fresh _ _

theorem footprint {p : Port} {pat : Pattern p} {x : p.El} {s rest : Store}
    (h : s.live.Perm (pat.bindings x ++ rest.live)) :
    s.held = held x + rest.held ∧ s.cells = cells x + rest.cells := by
  have hh := Store.sum_perm (h.map (fun e => e.2.held))
  have hc := Store.sum_perm (h.map (fun e => e.2.cells))
  simp only [List.map_append, List.sum_append, (pat.totals x).1, (pat.totals x).2] at hh hc
  exact ⟨hh, hc⟩

end Pattern
end V.Linear
