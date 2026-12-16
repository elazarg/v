import V.OwnerObservations
import V.LinearChecker
import V.Replacement

/- A contract shared by two independently linked libraries. Each library
   interprets the same source names in its own type environment. -/
namespace V.Linear.Opaque
open Owned

/-- Retain the names in a measure claim until a provider is chosen.
    Parameters are those of the reference. Compiled operands are positional. -/
structure Signature where
  params : List String
  input : OwnShape
  output : OwnShape
  claims : List MeasureClaim
  terms : Interface params.length
  allowance : Form params.length

namespace Signature

def caps (s : Signature) : Caps s.params.length :=
  ⟨some s.terms.grant, some s.terms.extra, some s.terms.frames, s.terms.debit, s.terms.growth⟩

def resolve (s : Signature) (ts : TypeEnv) (a b : Port) (claim : MeasureClaim) :
    Except String (PublicMeasure s.params.length) := do
  return (← ts.measureGoal (some a) b s.params claim).claim

def specialize (s : Signature) (ms : List (PublicMeasure s.params.length)) : Interface s.params.length :=
  { s.terms with measures := ms, progress := some s.allowance }

end Signature

/-- Evidence about this provider's actual charged body. The resolved
    paths stay local even when the public claims are reused elsewhere. -/
structure Implements (s : Signature) (ts : TypeEnv) {a b : Port}
    (p : Body s.params.length a b) where
  input : ts.resolveShape s.input = .ok a
  output : ts.resolveShape s.output = .ok b
  measures : List (MeasureProof p.flow)
  resolved : s.claims.mapM (s.resolve ts a b) = .ok (measures.map MeasureProof.toPublicMeasure)
  conforms : (s.specialize (measures.map MeasureProof.toPublicMeasure)).Conforms p
  prices : ∀ {xs : Vector Word s.params.length} {x : a.El} {space : Nat}
    {r : Owned.Receipt x b.El space}, p.flow.Covers xs r → s.caps.Holds xs r

namespace Implements

variable {s : Signature} {ts : TypeEnv} {a b : Port} {p : Body s.params.length a b}

/-- A caller may use the same resource formula on each implementation.
    Capacity is evaluated on the input owned by the selected implementation. -/
theorem funded (impl : Implements s ts p) (xs : Vector Word s.params.length)
    (x : a.El) (space : Nat) (room : s.allowance.eval (cells x - 1) xs ≤ space)
    (gate : Nat → Except String Unit)
    (openGate : ∀ n, n ≤ s.terms.grant.eval (cells x - 1) xs → gate n = .ok ()) :
    ∃ r, p.run xs x space gate = .ok r ∧ s.caps.Holds xs r.val ∧
      ((s.specialize (impl.measures.map MeasureProof.toPublicMeasure)).flow b).Covers xs r.val := by
  obtain ⟨r, run⟩ := impl.conforms.ready s.allowance rfl xs x space room
  have bounds := impl.prices r.property
  exact ⟨r, run gate (fun n hn => openGate n (Nat.le_trans hn (bounds.grant _ rfl))),
    bounds, impl.conforms.accepts r.property⟩

theorem amortized (impl : Implements s ts p) (u : Potential.Budget s.params.length)
    (mem : u ∈ s.terms.amortized) : Potential.Valid p u.paid u.width :=
  impl.conforms.amortized_ok u mem

private theorem member {f : α → Except String β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons z zs ih =>
    simp only [List.mapM_cons] at ok
    cases h : f z <;> simp only [h, bind, Except.bind] at ok
    · contradiction
    cases t : zs.mapM f <;> simp only [t, pure, Except.pure] at ok
    · contradiction
    cases ok
    rcases List.mem_cons.mp hx with rfl | mem
    · exact ⟨_, List.mem_cons_self, h⟩
    obtain ⟨y, hy, eq⟩ := ih t mem
    exact ⟨y, List.mem_cons_of_mem _ hy, eq⟩

/-- Look up a named promise and use it on the actual result of this
    implementation. The output payload is taken after the public exit tag.
    An input measure used as a word is clipped to the machine word range. -/
theorem measure (impl : Implements s ts p) {claim : MeasureClaim} (mem : claim ∈ s.claims) :
    ∃ m, s.resolve ts a b claim = .ok m ∧
      ∀ {xs : Vector Word s.params.length} {x : a.El} {space : Nat} {r : Owned.Receipt x b.El space},
        p.flow.Covers xs r → ∀ (payload : Port) (y : payload.El),
        tags r.out = (tags y).prepend m.prefixTags →
        (m.floor.lower Context.identity (tags x)).eval (valuation xs) ≤
          (m.path.read (tags y)).eval (valuation xs) := by
  obtain ⟨m, hm, resolved⟩ := member impl.resolved mem
  obtain ⟨cert, _, rfl⟩ := List.mem_map.mp hm
  refine ⟨_, resolved, ?_⟩
  intro xs x space r covered payload y ret
  exact cert.sound covered ret (Context.identity_valid xs) (Tags.refl _)
    (fun w => PublicMeasure.concrete payload y _ w _)

/-- A provider may issue an opaque ticket on one exit. Its release
    operation forwards the same named measure as spare space. Whenever
    that exit returns a ticket, a funded release makes the original
    word-sized request possible even at zero free cells. The private
    projection and the ticket type are local to this interpretation. -/
theorem retry {t : Signature} {ticket : Port} {q : Body t.params.length ticket .array}
    (issue : Implements s ts p) (release : Implements t ts q)
    {offer forward : MeasureClaim} (offered : offer ∈ s.claims) (forwarded : forward ∈ t.claims)
    {bs : List Bool} {path : MeasurePath} {w : Operand s.params.length}
    (produces : s.resolve ts a b offer = .ok ⟨bs, path, .word w⟩)
    (consumes : t.resolve ts ticket .array forward = .ok ⟨[], [], .input path⟩)
    {xs : Vector Word s.params.length} {x : a.El} {space : Nat} {r : Owned.Receipt x b.El space}
    (covered : p.flow.Covers xs r) (y : ticket.El) (returned : tags r.out = (tags y).prepend bs)
    (args : Vector Word t.params.length) (free : Nat)
    (room : t.allowance.eval (cells y - 1) args ≤ free) (gate : Nat → Except String Unit)
    (funding : ∀ n, n ≤ t.terms.grant.eval (cells y - 1) args → gate n = .ok ()) :
    ∃ u, q.run args y free gate = .ok u ∧ t.caps.Holds args u.val ∧
      ∀ remaining, ∃ pending, ((Owned.reserve (w.read xs).val).run u.val.out remaining).out =
        .inl pending := by
  obtain ⟨u, run, bounds, _⟩ := release.funded args y free room gate funding
  refine ⟨u, run, bounds, (Owned.reserve_at_any_space_iff _ _).mpr ?_⟩
  obtain ⟨_, h, first⟩ := issue.measure offered
  cases Except.ok.inj (h.symm.trans produces)
  obtain ⟨_, h, next⟩ := release.measure forwarded
  cases Except.ok.inj (h.symm.trans consumes)
  have lo := first covered ticket y returned
  change w.endpoint.eval (valuation xs) ≤ (path.read (tags y)).eval (valuation xs) at lo
  rw [Operand.eval_endpoint, PublicMeasure.concrete ticket y path _ (valuation args)] at lo
  have hi := next u.property .array u.val.out rfl
  change (path.read (tags y)).clip.eval (valuation args) ≤
    u.val.out.capacity - u.val.out.data.size at hi
  rw [Endpoint.eval_clip] at hi
  exact Nat.le_trans (Nat.le_min.mpr ⟨lo, Nat.le_sub_one_of_lt (w.read xs).isLt⟩) hi

end Implements
end V.Linear.Opaque
