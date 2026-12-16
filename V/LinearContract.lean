import V.LinearInterfaceShape

namespace V.Linear
open Owned

/-- Data available to callers without a provider's program or inferred paths.
    The grant and frame bound already include dispatch. -/
structure Interface (k : Nat) where
  grant : Time k
  extra : Form k
  frames : Nat
  debit : Option (Time k)
  growth : Option (Form k)
  visible : Bool
  measures : List (PublicMeasure k)
  conditions : List (PublicFact k)
  budgets : List (ExitBudget k)
  progress : Option (Form k) := none
  amortized : Option (Potential.Budget k) := none

namespace Interface

private def forExit (bs : List Bool) : List (ExitBudget k) → Caps k
  | [] => ⟨none, none, none, none, none⟩
  | b :: more => if b.prefixTags == bs then b.toCaps else forExit bs more

private theorem forExit_sound {f : Flow k} (bs : List Bool) (budgets : List (CheckedBudget f))
    {A B : Type} [Footprint A] [Footprint B] [Tagged A] [Tagged B]
    {x : A} {s : Nat} {xs : Vector Word k} {r : Receipt x B s} {payload : Tags}
    (h : f.Covers xs r) (eq : tags r.out = payload.prepend bs) :
    (forExit bs (budgets.map CheckedBudget.toExitBudget)).Holds xs r := by
  induction budgets with
  | nil => constructor <;> simp [forExit]
  | cons b tail ih =>
    simp only [List.map_cons, forExit, beq_iff_eq]
    split
    · rename_i same
      exact b.sound h (same ▸ eq : tags r.out = payload.prepend b.prefixTags)
    · exact ih

/-- Keep the previous promise if comparison is inconclusive. Soundness
    only requires that each choice is independently certified. -/
private def tighten (within : α → α → Bool) (base : α) : Option α → α
  | none => base
  | some v => if within v base then v else base

private theorem tighten_sound (within : α → α → Bool) (P : α → Prop)
    {base : α} {candidate : Option α} (old : P base) (ok : ∀ v ∈ candidate, P v) :
    P (tighten within base candidate) := by
  cases candidate with
  | none => exact old
  | some v =>
    simp only [tighten]
    split
    · exact ok v rfl
    · exact old

/-- A continuation can rely on the selected peaks even when the provider
    publishes no separate bound on net debit or retained growth. -/
private def effect (d : Interface k) (bs : List Bool) : Effect k :=
  let caps := forExit bs d.budgets
  let grant := tighten Time.dominated d.grant caps.grant
  let extra := tighten Form.dominated d.extra caps.extra
  { grant := .single grant, peak := .single (.ofForm extra)
    debit := tighten Time.dominated (tighten Time.dominated grant d.debit) caps.debit
    growth := tighten Form.dominated (tighten Form.dominated extra d.growth) caps.growth
    depth := tighten (· ≤ ·) d.frames caps.frames
    facts := publicFactsOf d.conditions bs }

def flow (d : Interface k) (out : Port) : Flow k :=
  ⟨(publicPathsOf out d.visible d.measures).map fun row => (row.2, d.effect row.1)⟩

/-- The link obligation is about every covered receipt, with arbitrary
    arguments, ownership values and ambient free space. -/
def Accepts (d : Interface k) (a out : Port) (f : Flow k) : Prop :=
  ∀ {xs : Vector Word k} {x : a.El} {s : Nat} {r : Receipt x out.El s},
    f.Covers xs r → (d.flow out).Covers xs r

/-- Receipt bounds describe successful executions. Progress also
    requires the provider to return a receipt at the promised allowance. -/
structure Conforms (d : Interface k) {a out : Port} (p : Body k a out) : Prop where
  accepts : d.Accepts a out p.flow
  ready : ∀ r ∈ d.progress, p.Ready r
  /-- Ordinary flow coverage cannot establish a relation on the concrete
      entry and exit owners. Check it separately on the selected code. -/
  amortized_ok : ∀ u ∈ d.amortized, Potential.Valid (a := a) (b := out) p u.paid u.width

variable {a out : Port} {f : Flow k}

theorem accepts_of_checks (cert : Certificate f)
    (all : cert.guard = .always)
    {grant : Time k} {extra : Form k} {frames : Nat}
    (hg : cert.grant = some grant) (he : cert.extra = some extra)
    (hd : cert.frames = some frames) (visible : Bool)
    (measures : List (MeasureProof f)) (conditions : List (ExitFact f)) (budgets : List (CheckedBudget f))
    (progress : Option (Form k)) (amortized : Option (Potential.Budget k)) :
    (Interface.mk grant extra frames cert.debit cert.growth visible (measures.map MeasureProof.toPublicMeasure)
      (conditions.map ExitFact.publicData) (budgets.map CheckedBudget.toExitBudget) progress amortized).Accepts a out f := by
  intro xs x s r h
  obtain ⟨row, mem, rel, payload, eq⟩ := publicPaths_cover (a := a) (out := out) visible measures h
  have general := cert.sound h (by simp [all, Guard.active])
  have selected := forExit_sound row.1 budgets h eq
  have need := tighten_sound Time.dominated (fun cap => r.need ≤ cap.eval (cells x - 1) xs)
    (general.grant grant (by simp [hg])) selected.grant
  have peak := tighten_sound Form.dominated (fun cap => r.peak ≤ cap.eval (cells x - 1) xs)
    (general.extra extra (by simp [he])) selected.extra
  have depth := tighten_sound (· ≤ ·) (fun cap => r.frames ≤ cap)
    (general.frames frames (by simp [hd])) selected.frames
  refine ⟨_, _, List.mem_map.mpr ⟨row, mem, rfl⟩, rel, ?_, ?_⟩
  · simp only [Effect.Covers, effect, Upper.eval_single, Time.eval_ofForm]
    refine ⟨need, ?_, peak, ?_, depth⟩
    · let P := fun cap : Time k => r.need ≤ r.give + cap.eval (cells x - 1) xs
      refine tighten_sound Time.dominated P ?_ selected.debit
      exact tighten_sound Time.dominated P (Nat.le_trans need (Nat.le_add_left _ _)) general.debit
    · let P := fun cap : Form k => cells r.out ≤ cells x + cap.eval (cells x - 1) xs
      refine tighten_sound Form.dominated P ?_ selected.growth
      exact tighten_sound Form.dominated P
        (Nat.le_trans r.fits (Nat.add_le_add_left peak _)) general.growth
  · exact publicFacts_hold conditions h eq _ _

/-- At a modular call the proof uses only the interface. The executable
    still uses the provider, including its original sequence of gates. -/
def link (d : Interface k) (provider : Body k a out) (ok : d.Accepts a out provider.flow)
    (args : Vector (Operand j) k) : Body j a out :=
  Code.withArgs (show Body k a out from
    ⟨d.flow out, fun xs x s gate => do
      let ⟨r, h⟩ ← provider.run xs x s gate
      return ⟨r, ok h⟩⟩) args

/-- Substitution preserves the entire flow used by any following proof,
    including its path transformers, even if the two bodies differ. -/
theorem substitute (d : Interface k) (p q : Body k a out)
    (hp : d.Accepts a out p.flow) (hq : d.Accepts a out q.flow)
    (args : Vector (Operand j) k) :
    (d.link p hp args).flow = (d.link q hq args).flow := rfl

theorem run_link (d : Interface k) (p : Body k a out) (hp : d.Accepts a out p.flow)
    (args : Vector (Operand j) k) (xs : Vector Word j) (x : a.El) (s : Nat)
    (gate : Nat → Except String Unit) :
    ((d.link p hp args).run xs x s gate).map Subtype.val =
      (p.run (args.map (Operand.read xs)) x s gate).map Subtype.val := by
  simp only [link, Code.withArgs]
  cases p.run (args.map (Operand.read xs)) x s gate <;> rfl

end Interface

/-- Require an explicit, unconditional budget. Inferring even one missing
    component here would couple a client's proof to the linked provider. -/
def Function.interface (g : Function) (visible : Bool) :
    Except String {d : Interface g.decl.params.length // d.Conforms (a := g.input) (out := g.output) (g.body.charge 1)} := do
  let missing := s!"call contract {g.decl.name} requires unconditional grant, extra_cells and frames"
  for cert in g.certificates do
    if all : cert.guard = .always then
      match hg : cert.grant, he : cert.extra, hd : cert.frames with
      | some grant, some extra, some frames =>
        return ⟨_, ⟨Interface.accepts_of_checks (a := g.input) (out := g.output)
          cert all (grant := grant) (extra := extra) (frames := frames)
          hg he hd visible g.measures g.conditions g.budgets g.progress g.amortized,
          g.progress_ok, g.amortized_ok⟩⟩
      | _, _, _ => throw missing
  throw missing

end V.Linear
