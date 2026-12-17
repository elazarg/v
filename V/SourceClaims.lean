import V.Claims
import V.Scan

/-!
# Named source and checked commands

The input is the dependency graph produced by the loader. Filesystem
resolution and the choice of graph are outside these statements. The
executable parser returns evidence identifying the body and optional
claim in the root token stream with the code used for every command.
-/
namespace V.Named
open Store

structure Parsed (root : Modules.Project) where
  claim : Option Claim
  block : Program
  source : ∃ tokens body, root.tail = "pool" :: tokens ∧
    headerAndBody tokens = .ok (claim, body) ∧
    compile root.lib root.procs body root.types root.site = .ok block

def parsePool (root : Modules.Project) : Except String (Parsed root) :=
  match ht : root.tail with
  | "pool" :: tokens =>
    match hc : headerAndBody tokens with
    | .error e => .error e
    | .ok (claim,body) =>
      match hp : compile root.lib root.procs body root.types root.site with
      | .error e => .error e
      | .ok block => .ok ⟨claim,block,tokens,body,ht,hc,hp⟩
  | _ => .error "expected pool"

def compileGraph (files : List Modules.SourceFile) : Except String Program := do
  let root ← Modules.elaborate files
  let parsed ← parsePool root
  return parsed.block

namespace Parsed
variable {root : Modules.Project} (p : Parsed root)

theorem compiled {files : List Modules.SourceFile} (graph : Modules.elaborate files = .ok root)
    (parsed : parsePool root = .ok p) : compileGraph files = .ok p.block := by
  simp [compileGraph, graph, parsed, bind, Except.bind, pure, Except.pure]

theorem check_sound (b : Budget) (funded : p.block.check b = true) :
    p.block.code.admit sem () b = some (p.block.code.run sem () b.cells) :=
  p.block.check_sound b funded

theorem run_sound (s steps frames : Nat) (r : Evaluate.Receipt p.block.code () s)
    (fits : Evaluate.fits r ⟨steps,s,frames⟩ = .ok ()) :
    p.block.code.admit sem () ⟨steps,s,frames⟩ = some r.out ∧
    p.block.code.history sem observe () s = r.log ∧
    let final := r.out.2.remaining ⟨steps,s,frames⟩
    final.cells = s ∧ final.frames = frames ∧ final.steps ≤ steps ∧
      (final.steps : Int) + r.out.2.steps.net = steps := by
  have h := Evaluate.fits_sound r steps frames fits
  exact ⟨h,r.exactLog,p.block.settled _ _ h⟩

/-- The exact minimum grant at fixed storage and depth follows from the
same receipt that is printed by funding. -/
theorem funding_iff (s steps frames : Nat) (r : Evaluate.Receipt p.block.code () s) :
    p.block.code.admit sem () ⟨steps,s,frames⟩ = some r.out ↔
    r.out.2.steps.peak ≤ steps ∧ r.out.2.cells.peak ≤ s ∧ r.out.2.frames.peak ≤ frames := by
  rw [Prog.admit_iff valid, r.exactRun, eq_self, true_and]
  rfl

theorem verify_sound (g : Verify.Goal) (s : Nat)
    (endpoint : {last // Verify.sweep p.block.code g s Evaluate.changes = .ok last}) :
    ∀ n ≥ s, Verify.Holds p.block.code g n :=
  Verify.sweep_sound endpoint.property

theorem header_sound (c : Claim) (declared : p.claim = some c)
    (endpoint : {last // Verify.sweep p.block.code c.goal c.budget.cells Evaluate.changes = .ok last}) :
    (∃ tokens body, root.tail = "pool" :: tokens ∧ headerAndBody tokens = .ok (some c,body) ∧
      compile root.lib root.procs body root.types root.site = .ok p.block) ∧
    ∀ n ≥ c.budget.cells, Verify.Holds p.block.code c.goal n := by
  exact ⟨declared ▸ p.source,p.verify_sound _ _ endpoint⟩

abbrev Table (s : Nat) :=
  {rs : List Profile.Row // Profile.table p.block.code s Evaluate.changes = some rs}

theorem explore_iff (s : Nat) (rows : p.Table s) (draw depth : Nat) :
    (∀ t ≥ s, p.block.code.admit sem () ⟨draw,t,depth⟩ = some (p.block.code.run sem () t)) ↔
    Profile.enough rows.val = true ∧ Profile.steps rows.val ≤ draw ∧ Profile.frames rows.val ≤ depth :=
  Profile.funding_iff rows.property draw depth

theorem require_iff (rows : p.Table 0) (g : Verify.Goal) (n : Nat) :
    (∃ k, Profile.required g rows.val = some k ∧ k ≤ n) ↔
    ∀ t ≥ n, Verify.Holds p.block.code g t :=
  Profile.least_storage rows.property g n

theorem compare_sound {other : Modules.Project} (q : Parsed other) (s : Nat)
    (a : p.Table s) (b : q.Table s) (ok : Profile.conflicts a.val b.val = []) :
    ∀ n ≥ s, (drops p.block.code n).map Buffer.data = (drops q.block.code n).map Buffer.data :=
  Profile.same_outputs a.property b.property ok

/-- A headerless pool has no delivery obligation. Otherwise the checked
claim covers every allowed storage size. -/
def Honors : Prop :=
  ∀ c, p.claim = some c → ∀ n ≥ c.budget.cells, Verify.Holds p.block.code c.goal n

/-- Re-elaboration may change any imported body or price. The same pool
tokens still declare the same claim, so both sweeps buy the original goal. -/
theorem relink_sound {other : Modules.Project} (q : Parsed other)
    (same : root.tail = other.tail) (old : p.Honors) (new : q.Honors) :
    p.claim = q.claim ∧ ∀ c, p.claim = some c → ∀ n ≥ c.budget.cells,
      Verify.Holds p.block.code c.goal n ∧ Verify.Holds q.block.code c.goal n := by
  obtain ⟨ts, _, src, h, _⟩ := p.source
  obtain ⟨us, _, dst, k, _⟩ := q.source
  rw [same, dst] at src
  have eq : us = ts := (List.cons.inj src).2
  subst us
  have claim := (Prod.mk.inj (Except.ok.inj (h.symm.trans k))).1
  exact ⟨claim, fun c decl n room => ⟨old c decl n room, new c (claim.symm.trans decl) n room⟩⟩

end Parsed

/-- Evidence carried by a successful library comparison. -/
def Compatible (new old : Modules.Project) : Prop :=
  new.types.covers old.types = true ∧ conforms new.procs old.procs = true ∧
    ∃ msg, Modules.against new.lib old.lib = .ok msg

/-- The provider compared against the original contract is exactly the
one in the rebuilt registry. Rewire.edges and Rewire.unique_paths describe
the substitution at every import site, including transitive dependencies. -/
def Relinked (files provider : List Modules.SourceFile) (key : System.FilePath) : Prop :=
  ∃ entry client imports plan impl spec candidate rest,
    Modules.registry files = .ok ((entry,client) :: imports) ∧
    imports.lookup key = some spec ∧
    Modules.rewire files provider key = .ok plan ∧
    Modules.registry plan.sources = .ok ((entry,candidate) :: rest) ∧
    rest.lookup plan.target = some impl ∧ Compatible impl spec ∧
    client.tail = candidate.tail ∧
    ∃ (p : Parsed client) (q : Parsed candidate),
      p.claim = q.claim ∧ ∀ c, p.claim = some c → ∀ n ≥ c.budget.cells,
        Verify.Holds p.block.code c.goal n ∧ Verify.Holds q.block.code c.goal n

end V.Named
