import V2.Evaluate
import V2.Require

/-!
# Certified execution of the cell sweep

Collect each path once, share a stable prefix and thread the remaining
checker allowance across probes. Proofs erase to the rows and endpoint
used by the CLI. The reference definitions remain unchanged.
-/
namespace V2.Evaluate
open Store Verify

def changes := 4096

variable {p : Program} {s : Nat}

def fits (r : Receipt p () s) (b : Budget) : Except Prog.Denied Unit :=
  if h : r.out.2.Fits b then .ok () else
    let u := r.out.2
    .error ⟨⟨u.steps.peak,u.cells.peak,u.frames.peak⟩,b,by
      simp only [Usage.Fits] at h
      dsimp [u]
      omega⟩

theorem fits_sound (r : Receipt p () s) (steps frames : Nat)
    (h : fits r ⟨steps,s,frames⟩ = .ok ()) :
    p.admit sem () ⟨steps,s,frames⟩ = some r.out := by
  refine (Prog.admit_iff valid _ _ _ _).mpr ⟨r.exactRun,?_⟩
  unfold fits at h
  split at h
  · assumption
  · contradiction

private theorem paid (r : Receipt p () s) (g : Goal)
    (h : fits r (g.budget s) = .ok ())
    (ok : g.accepts (r.log.filterMap Event.buffer?) = true) :
    probe p g s = .ok (jump r.log) := by
  have yes := fits_sound r g.steps g.frames h
  change p.admit sem () (g.budget s) = some r.out at yes
  unfold Prog.admit at yes
  unfold probe
  cases eq : p.attempt sem () (g.budget s) with
  | error e => simp [eq,Except.toOption] at yes
  | ok out => simp only [events_eq,r.exactLog,ok,ite_true]

private def asRow (r : Receipt p () s) : Profile.Row :=
  ⟨s,jump r.log,r.out.2,(r.log.filterMap Event.buffer?).map Buffer.data⟩

private theorem asRow_eq (r : Receipt p () s) : Profile.row p s = asRow r := by
  simp only [Profile.row,Prog.trace_eq,asRow,r.exactRun,r.exactLog]

abbrev Retry (p : Program) (s : Nat) :=
  (t : Nat) → s ≤ t → Nat → Except String (Receipt p () t)

private def later {t : Nat} (again : Retry p s) (le : s ≤ t) : Retry p t :=
  fun n h => again n (Nat.le_trans le h)

private def moreRows {s : Nat} (r : Receipt p () s) (again : Retry p s) (gas : Nat) :
    Except String {rs : List Profile.Row // Profile.table p s gas = some rs} := do
  let item := asRow r
  match eq : item.gap with
  | none =>
    return ⟨[item],by rw [Profile.table,asRow_eq r]; simp [← show item = asRow r from rfl,eq]⟩
  | some gap =>
    match gasEq : gas with
    | 0 => throw s!"inconclusive after {changes} reservation changes"
    | n+1 =>
      let le := Nat.le_add_right s gap
      let next ← again (s+gap) le r.left
      let rest ← moreRows next (later again le) n
      return ⟨item :: rest.val,by
        rw [Profile.table,asRow_eq r]
        simp [← show item = asRow r from rfl,eq,gasEq,rest.property]⟩

def table (p : Program) (start : Nat) :
    Except String {rs : List Profile.Row // Profile.table p start changes = some rs} := do
  let plan ← prepare p () start none allowance
  moreRows plan.first plan.again changes

abbrev Stop := Sum String Failure

private def laterError (n : Nat) (msg : String) : Stop := .inl s!"at {n} cells, {msg}"

private def visit {s : Nat} (r : Receipt p () s) (again : Retry p s) (g : Goal) (gas : Nat) :
    Except Stop {last : Nat // sweep p g s gas = .ok last} := do
  match h : fits r (g.budget s) with
  | .error why => throw (.inr (.denied s why))
  | .ok _ =>
    let bs := r.log.filterMap Event.buffer?
    if ok : g.accepts bs = true then
      have proof := paid r g h ok
      match eq : jump r.log with
      | none =>
        return ⟨s,by rw [sweep,proof,eq]⟩
      | some gap =>
        match gasEq : gas with
        | 0 => throw (.inr (.unknown s))
        | n+1 =>
          let le := Nat.le_add_right s gap
          let next ← (again (s+gap) le r.left).mapError (laterError (s+gap))
          let rest ← visit next (later again le) g n
          return ⟨rest.val,by rw [gasEq,sweep,proof,eq]; exact rest.property⟩
    else throw (.inr (.mismatch s bs))

def verify (p : Program) (g : Goal) (start : Nat) :
    Except Stop {last : Nat // sweep p g start changes = .ok last} := do
  let plan ← (prepare p () start (some g.steps) allowance).mapError (laterError start)
  visit plan.first plan.again g changes

end V2.Evaluate
