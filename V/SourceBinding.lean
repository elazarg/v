import V.CheckedBinding

namespace V.Pool
open Linear

variable {p : Pool} {k : Nat} {a b : Port}

-- Independent links carry distinct dependent types for their arguments
-- and ports. Move only across the signature equalities from the check.
private theorem align_call {i j : Nat} {c d : Port}
    (call : Vector (Operand k) i → Elaborated k c d)
    (arity : i = j) (input : c = a) (output : d = b)
    (xs : Vector (Operand k) j) (ys : Vector (Operand k) i)
    (same : HEq xs ys) :
    HEq (input ▸ output ▸ call (arity.symm ▸ xs) : Elaborated k a b) (call ys) := by
  subst j c d
  cases same
  rfl

/-- Specialize a replacement proof using the interface and operands
    actually compiled on each side of a shared call site. -/
theorem contract_refines {f g : Linear.Function} {types other : List LinearType} {result}
    (checked : Replacement.check f g types other = .ok result)
    {ref alt} (hr : f.interface (f.output.publicExits types) = .ok ref)
    (ha : g.interface (g.output.publicExits other) = .ok alt)
    (xs : Vector (Operand k) f.decl.params.length)
    (ys : Vector (Operand k) g.decl.params.length) (same : HEq xs ys)
    (left right : Elaborated k a b)
    (input : f.input = a) (output : f.output = b)
    (hl : HEq left (Elaborated.contract f ref.val ref.property xs))
    (hh : HEq right (Elaborated.contract g alt.val alt.property ys)) :
    left.Refines right := by
  obtain ⟨arity, hin, hout, _, _, r, s, calls⟩ := Replacement.check_contract checked
  have er := Except.ok.inj (r.symm.trans hr)
  have es := Except.ok.inj (s.symm.trans ha)
  rw [er, es] at calls
  subst a b
  have ha' := align_call (Elaborated.contract g alt.val alt.property) arity hin hout xs ys same
  have eq := eq_of_heq (ha'.trans hh.symm)
  rw [eq_of_heq hl, ← eq]
  exact calls xs

theorem ResolvesOwner.of_find {fs : List Linear.Function} {name : String}
    (f : Linear.Function) (found : fs.find? (·.decl.name == name) = some f)
    (xs : Vector Word f.decl.params.length) :
    ResolvesOwner fs name (xs.toList.map Fin.val) (a := f.input) (b := f.output) xs f.body := by
  exact .resolved f xs (Linear.resolve_of_find f found xs)

/-- One lookup proof per compiled client covers all argument values. -/
def LinksOwner (t : Borrow.Table) (name : String) (u : Elaborated k a b) : Prop :=
  ∀ xs : Vector Word k, ResolvesOwner t.owners name (xs.toList.map Fin.val)
    (a := a) (b := b) xs u.code

theorem LinksOwner.atBinding {t : Borrow.Table} {name : String}
    {u : Elaborated k a b} (link : LinksOwner t name u) {s : Store}
    (c : OwnerBinding s a b) (xs : Vector Word k)
    (fn : c.fn = name) (args : c.values = xs.toList.map Fin.val) :
    ResolvesOwner t.owners c.fn c.values (a := a) (b := b) xs u.code := by
  rw [fn, args]
  exact link xs

/-- Install either linked table on the same prefix. Lookup and refinement
    are proved once per client. The caller supplies one well-formed binding
    and the reference resource premises, including its argument reads. -/
theorem Plan.settle_links (plan : Plan p) (env : List Entry) {t other : Borrow.Table}
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k)
    {name : String} {u v : Elaborated k a b}
    (left : LinksOwner t name u) (right : LinksOwner other name v) (h : u.Refines v)
    (fn : c.fn = name) (args : c.values = xs.toList.map Fin.val)
    (space : u.requiredSpace.eval (Owned.cells c.taken.value - 1) xs ≤ p.cells - plan.state.store.cells)
    (steps : c.reads + ((u.code.charge 1).estimate xs c.taken.value).grant.eval
      (Owned.cells c.taken.value - 1) xs ≤ plan.state.free)
    (frames : ((u.code.charge 1).estimate xs c.taken.value).depth ≤ p.frames) :
    c.Admitted {plan with functions := t} env xs u.code ∧
    c.Admitted {plan with functions := other} env xs v.code := by
  exact Plan.both_of_refines {plan with functions := t} env other c xs h
    (left.atBinding c xs fn args) (right.atBinding c xs fn args) space steps frames

end V.Pool
