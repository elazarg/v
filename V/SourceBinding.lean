import V.CheckedBinding

namespace V.Pool
open Linear

variable {p : Pool} {k : Nat} {a b : Port}

theorem ok_get {α : Type} (x : Except String α) (h : x.toOption.isSome) :
    x = .ok (x.toOption.get h) := by cases x <;> first | rfl | contradiction

/-- The provider table determines the parameter count and internal ports.
    Package their agreement with a single call site at the boundary. -/
structure ContractCall (k : Nat) (a b : Port) where
  provider : Linear.Function
  types : List LinearType
  input : provider.input = a
  output : provider.output = b
  args : Vector (Operand k) provider.decl.params.length
  published : (provider.interface (provider.output.publicExits types)).toOption.isSome

namespace ContractCall

def spec (s : ContractCall k a b) :=
  (s.provider.interface (s.provider.output.publicExits s.types)).toOption.get s.published

def elaborate (s : ContractCall k a b) : Elaborated k a b :=
  cast (show Elaborated k s.provider.input s.provider.output = Elaborated k a b by rw [s.input, s.output])
    (Elaborated.contract s.provider s.spec.val s.spec.property s.args)

private theorem specializes (s : ContractCall k a b) :
    HEq s.elaborate (Elaborated.contract s.provider s.spec.val s.spec.property s.args) := by
  obtain ⟨_, _, rfl, rfl, _, _⟩ := s
  rfl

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

/-- The operands are unchanged when the candidate's signature is
    identified with the original one. Its progress requirement may shrink. -/
theorem refines (l r : ContractCall k a b) {result}
    (checked : Replacement.check l.provider r.provider l.types r.types = .ok result)
    (same : HEq l.args r.args) : l.elaborate.Refines r.elaborate := by
  obtain ⟨arity, hin, hout, _, _, left, right, calls⟩ := Replacement.check_contract checked
  rw [Except.ok.inj (left.symm.trans (ok_get _ l.published)),
      Except.ok.inj (right.symm.trans (ok_get _ r.published))] at calls
  have h := align_call (Elaborated.contract r.provider r.spec.val r.spec.property)
    arity hin hout l.args r.args same
  have lhs := l.specializes
  have rhs := r.specializes.trans h.symm
  have bound := calls l.args
  exact transfer l.input l.output lhs rhs bound
where
  transfer {i j : Port} {x y : Elaborated k a b} {u v : Elaborated k i j}
      (input : i = a) (output : j = b) (hx : HEq x u) (hy : HEq y v)
      (h : u.Refines v) : x.Refines y := by
    subst i j
    rw [eq_of_heq hx, eq_of_heq hy]
    exact h

/-- Compare each arity with zero independently. Reducing the two
    linked tables against each other can be prohibitively expensive. -/
theorem same_empty (l r : ContractCall k a b)
    (left : l.provider.decl.params.length = 0)
    (right : r.provider.decl.params.length = 0) : HEq l.args r.args :=
  (empty l.args left).trans (empty r.args right).symm
where
  empty {n : Nat} (v : Vector (Operand k) n) (h : n = 0) :
      HEq v (#v[] : Vector (Operand k) 0) := by
    subst n
    exact heq_of_eq (by ext i hi; omega)

/-- A client can use the same prefix and continuation under both links. -/
theorem refines_between {i o : Port} {x y : Elaborated k i o}
    (l r : ContractCall k a b) (pre : Elaborated k i a) (post : Elaborated k b o)
    (left : x = pre.seq (l.elaborate.seq post)) (right : y = pre.seq (r.elaborate.seq post))
    {result} (checked : Replacement.check l.provider r.provider l.types r.types = .ok result)
    (same : HEq l.args r.args) : x.Refines y := by
  subst x y
  exact (Elaborated.Refines.refl pre).seq ((l.refines r checked same).seq (.refl post))

end ContractCall

/-- A checked lookup retains the arity and ports, so the same linked
    declaration supplies the executable code and its displayed allowance. -/
inductive OwnerAt (t : Borrow.Table) (name : String) : Nat → Port → Port → Type where
  | found (f : Linear.Function) (ok : t.owners.find? (·.decl.name == name) = some f) :
      OwnerAt t name f.decl.params.length f.input f.output

namespace OwnerAt

variable {t : Borrow.Table} {name : String}

def compiled (owner : OwnerAt t name k a b) : Elaborated k a b :=
  match owner with
  | .found f _ => ⟨f.body, f.requiredSpace, f.ready, none⟩

def allowance (owner : OwnerAt t name k a b) : Vector Word k → a.El → CallAllowance :=
  match owner with
  | .found f _ => callAllowance f

theorem resolves (owner : OwnerAt t name k a b) {s : Store}
    (c : OwnerBinding s a b) (xs : Vector Word k)
    (fn : c.fn = name) (args : c.values = xs.toList.map Fin.val) :
    ResolvesOwner t.owners c.fn c.values (a := a) (b := b) xs owner.compiled.code := by
  rw [fn, args]
  cases owner with
  | found f ok => exact .resolved f xs (Linear.resolve_of_find f ok xs)

theorem allowance_eq (owner : OwnerAt t name k a b) (xs : Vector Word k) (x : a.El) :
    let u := owner.compiled
    let estimate := (u.code.charge 1).estimate xs x
    let cap := Owned.cells x - 1
    owner.allowance xs x =
      ⟨estimate.grant.eval cap xs, u.requiredSpace.eval cap xs, estimate.depth⟩ := by
  cases owner
  rfl

end OwnerAt

/-- Install either linked table on the same prefix. Lookup and refinement
    are proved once per client. The caller supplies one well-formed binding
    and only the reference allowance, including its argument reads. -/
theorem Plan.settle_links (plan : Plan p) (env : List Entry) {t other : Borrow.Table}
    (c : OwnerBinding plan.state.store a b) (xs : Vector Word k)
    {name : String} (left : OwnerAt t name k a b) (right : OwnerAt other name k a b)
    (h : left.compiled.Refines right.compiled)
    (fn : c.fn = name) (args : c.values = xs.toList.map Fin.val) :
    let bound := (left.allowance xs c.taken.value).withReads c.reads
    bound.freeCells ≤ p.cells - plan.state.store.cells →
    bound.grant ≤ plan.state.free → bound.frames ≤ p.frames →
    c.Admitted {plan with functions := t} env xs left.compiled.code ∧
    c.Admitted {plan with functions := other} env xs right.compiled.code := by
  rw [left.allowance_eq]
  exact Plan.both_of_refines {plan with functions := t} env other c xs h
    (left.resolves c xs fn args) (right.resolves c xs fn args)

end V.Pool
