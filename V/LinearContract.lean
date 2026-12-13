import V.LinearInterfaceShape

namespace V.Linear
open Owned

/-- Data available to callers without a provider's program or inferred paths.
    The grant and frame bound already include dispatch. -/
structure Interface (k : Nat) where
  grant : Time k
  extra : Form k
  frames : Nat
  visible : Bool
  spares : List (PublicSpare k)
  conditions : List (PublicFact k)
  budgets : List (ExitBudget k)

namespace Interface

/-- Use a published refinement only when it improves the unconditional
    bound. Failure to compare two expressions keeps the general promise. -/
private def choose (bs : List Bool) (caps : List (ExitBudget k)) (field : ExitBudget k → Option α)
    (default : α) (within : α → α → Bool) : α :=
  match caps with
  | [] => default
  | b :: more =>
    if b.prefixTags == bs then
      match field b with
      | some v => if within v default then v else default
      | none => default
    else choose bs more field default within

private theorem choose_sound {f : Flow k} (bs : List Bool) (caps : List (CheckedBudget f))
    (field : ExitBudget k → Option α) (default : α) (within : α → α → Bool)
    (P : α → Prop) (base : P default)
    (ok : ∀ b : CheckedBudget f, bs = b.prefixTags → ∀ v ∈ field b.toExitBudget, P v) :
    P (choose bs (caps.map CheckedBudget.toExitBudget) field default within) := by
  induction caps with
  | nil => exact base
  | cons b tail ih =>
    simp only [List.map_cons, choose, beq_iff_eq]
    split
    · rename_i same
      split
      · rename_i v h
        split
        · exact ok b same.symm v h
        · exact base
      · exact base
    · exact ih

/-- Omit unpromised savings. The entire grant could be debited and all
    extra cells could be retained. No room or identity tests cross the call. -/
private def effect (d : Interface k) (bs : List Bool) : Effect k :=
  let grant := choose bs d.budgets ExitBudget.grant d.grant Time.dominated
  let extra := choose bs d.budgets ExitBudget.extra d.extra Form.dominated
  { grant := .single grant, debit := grant, peak := .single (.ofForm extra), growth := extra,
    depth := choose bs d.budgets ExitBudget.frames d.frames (· ≤ ·)
    facts := publicFactsOf d.conditions bs }

def flow (d : Interface k) (out : Port) : Flow k :=
  ⟨(publicPathsOf out d.visible d.spares).map fun row => (row.2, d.effect row.1)⟩

/-- The link obligation is about every covered receipt, with arbitrary
    arguments, ownership values and ambient free space. -/
def Accepts (d : Interface k) (a out : Port) (f : Flow k) : Prop :=
  ∀ {xs : Vector Word k} {x : a.El} {s : Nat} {r : Receipt x out.El s},
    f.Covers xs r → (d.flow out).Covers xs r

variable {a out : Port} {f : Flow k}

theorem accepts_of_checks (cert : Certificate f)
    (all : cert.guard = .always)
    {grant : Time k} {extra : Form k} {frames : Nat}
    (hg : cert.grant = some grant) (he : cert.extra = some extra)
    (hd : cert.frames = some frames) (visible : Bool)
    (spares : List (SpareProof f)) (conditions : List (ExitFact f)) (budgets : List (CheckedBudget f)) :
    (Interface.mk grant extra frames visible (spares.map SpareProof.publicData)
      (conditions.map ExitFact.publicData) (budgets.map CheckedBudget.toExitBudget)).Accepts a out f := by
  intro xs x s r h
  obtain ⟨row, mem, rel, payload, eq⟩ := publicPaths_cover (a := a) (out := out) visible spares h
  obtain ⟨g, e, d⟩ := cert.sound h (by simp [all, Guard.active])
  have need := choose_sound row.1 budgets ExitBudget.grant grant Time.dominated
    (fun cap => r.need ≤ cap.eval (cells x - 1) xs) (g grant (by simp [hg]))
    (fun b same => (b.sound h (same ▸ eq : tags r.out = payload.prepend b.prefixTags)).1)
  have peak := choose_sound row.1 budgets ExitBudget.extra extra Form.dominated
    (fun cap => r.peak ≤ cap.eval (cells x - 1) xs) (e extra (by simp [he]))
    (fun b same => (b.sound h (same ▸ eq : tags r.out = payload.prepend b.prefixTags)).2.1)
  have depth := choose_sound row.1 budgets ExitBudget.frames frames (· ≤ ·)
    (fun cap => r.frames ≤ cap) (d frames (by simp [hd]))
    (fun b same => (b.sound h (same ▸ eq : tags r.out = payload.prepend b.prefixTags)).2.2)
  refine ⟨_, _, List.mem_map.mpr ⟨row, mem, rfl⟩, rel, ?_, ?_⟩
  · simp only [Effect.Covers, effect, Upper.eval_single, Time.eval_ofForm] at *
    exact ⟨need, Nat.le_trans need (Nat.le_add_left _ _), peak,
      Nat.le_trans r.fits (Nat.add_le_add_left peak _), depth⟩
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
    Except String {d : Interface g.decl.params.length // d.Accepts g.input g.output g.flow} := do
  let missing := s!"call contract {g.decl.name} requires unconditional grant, extra_cells and frames"
  for cert in g.certificates do
    if all : cert.guard = .always then
      match hg : cert.grant, he : cert.extra, hd : cert.frames with
      | some grant, some extra, some frames =>
        return ⟨_, Interface.accepts_of_checks (a := g.input) (out := g.output)
          cert all (grant := grant) (extra := extra) (frames := frames)
          hg he hd visible g.spares g.conditions g.budgets⟩
      | _, _, _ => throw missing
  throw missing

end V.Linear
