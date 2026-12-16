import V2.Imports
import V2.SourceClaims

/-!
# Portable admission of named source clients

Each named procedure call exposes a replaceable slot. All other code is
fixed. The original environment reconstructs the linked source exactly.
The stored price covers every well-typed provider environment, even when
a provider changes the exit selected by the client.
-/
namespace V2.Static
open Store Named

/-- Bind matching procedure slots. A slot with no supplied implementation
keeps its own body, recursively applying the environment to nested calls. -/
def Providers.select (impl : List Procedure) : Providers :=
  ⟨fun b => if h : impl.any b.accepts then some (b.resolve impl h) else none⟩

/-- Conformance guarantees actual replacement at each requested public
signature. There is no fallback to the old body at these slots. -/
theorem Providers.selected {impl spec : List Procedure} (ok : conforms impl spec = true)
    {p : Procedure} (pub : p ∈ spec) :
    ∃ f, (Providers.select impl).lookup p.signature = some f ∧
      p.invoke.link (Providers.select impl) = f.code := by
  have h : impl.any p.signature.accepts = true := List.all_eq_true.mp ok p pub
  have eq : (Providers.select impl).lookup p.signature = some (p.signature.resolve impl h) := by
    simp only [Providers.select, h, dite_true]
  refine ⟨_, eq, ?_⟩
  simp only [Procedure.invoke, eq]
  rfl

namespace Block
variable (p : Block unitSize unitSize)

def portableQuote : Usage := p.portable.plan.atSize p.portable.growth

def portableCheck (b : Budget) : Bool := decide (p.portableQuote.Fits b)

theorem portable_bound (env : Providers) (s : Nat) :
    ((p.link env).run sem () s).2.Le p.portableQuote := by
  let cap := p.portable.growth
  have h := p.priced env
  have room : unitSize.size () + (infer (p.link env)).growth ≤ cap := by
    simpa only [unitSize, Nat.zero_add, costOf, cap] using h.1
  have work := (p.shaped env).covered () s cap room
  have paid := work.weaken ((offer_sound _ _).trans (h.2 cap))
  simpa only [Covered, Funded, unitSize, Nat.zero_add, Int.natCast_zero, Int.add_zero,
    Int.zero_add, Usage.Le, Demand.Le, portableQuote, cap] using paid

theorem portable_sound (b : Budget) (ok : p.portableCheck b = true) (env : Providers) :
    (p.link env).admit sem () b = some ((p.link env).run sem () b.cells) ∧
    let u := ((p.link env).run sem () b.cells).2
    u.cells.net = 0 ∧ u.frames.net = 0 ∧ 0 ≤ u.steps.net := by
  have fits : p.portableQuote.Fits b := of_decide_eq_true ok
  exact ⟨(Prog.admit_iff Store.valid _ _ _ _).mpr ⟨rfl, fits.mono (p.portable_bound env _)⟩,
    by simpa [Balanced, unitSize] using (p.shaped env).balanced () b.cells⟩

end Block
end V2.Static

namespace V2.Named
open Store Static

theorem Parsed.portable_sound {root : Modules.Project} (p : Parsed root)
    (b : Budget) (ok : p.block.portableCheck b = true) (env : Providers) :
    (p.block.link env).admit sem () b = some ((p.block.link env).run sem () b.cells) :=
  (p.block.portable_sound b ok env).1

/-- Keep the same parsed pool and fill its procedure slots with a library.
The replacement is actually used for every matching public procedure.
Every larger cell count is admitted, including those that change exits. -/
theorem Parsed.substitute {root : Modules.Project} (p : Parsed root)
    (b : Budget) (ok : p.block.portableCheck b = true)
    {impl spec : List Procedure} (conformsTo : conforms impl spec = true) :
    let env := Providers.select impl
    (∀ f ∈ spec, ∃ g, env.lookup f.signature = some g ∧ f.invoke.link env = g.code) ∧
    ∀ n, b.cells ≤ n →
      (p.block.link env).admit sem () { b with cells := n } =
        some ((p.block.link env).run sem () n) := by
  refine ⟨fun _ member => Providers.selected conformsTo member, fun n more => ?_⟩
  have h : p.block.portableQuote.Fits b := of_decide_eq_true ok
  have fits : p.block.portableQuote.Fits { b with cells := n } :=
    ⟨h.1, Nat.le_trans h.2.1 more, h.2.2⟩
  exact p.portable_sound _ (decide_eq_true fits) _

end V2.Named
