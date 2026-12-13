import V.LinearFlow
import V.LinearCap

namespace V.Linear
open Owned

/-- A hint selects a slice of the ordinary function domain. It never
    restricts which arguments a client is allowed to pass. -/
inductive Guard (k : Nat) where
  | always
  | equal (i : Fin k) (value : Operand k)
  deriving DecidableEq

namespace Guard

def active (xs : Vector Word k) : Guard k → Bool
  | .always => true
  | .equal i w => xs[i.val] == w.read xs

def substArgs (g : Guard k) : Vector (Operand k) k := Vector.ofFn fun i =>
  match g with
  | .always => .param i
  | .equal j w => if i = j then w else .param i

theorem subst_eq {g : Guard k} {xs : Vector Word k} (h : g.active xs) :
    g.substArgs.map (Operand.read xs) = xs := by
  apply Vector.ext
  intro n hn
  cases g with
  | always => simp [substArgs, Operand.read]
  | equal j w =>
    simp [active] at h
    simp only [substArgs, Vector.getElem_map, Vector.getElem_ofFn]
    split
    · rename_i eq
      rw [← eq] at h
      exact h.symm
    · rfl

def compile (names : List String) : Option (String × OwnArg) → Except String (Guard names.length)
  | none => .ok .always
  | some (name,value) => do
    let i := names.idxOf name
    if h : i < names.length then
      let x : Fin names.length := ⟨i, h⟩
      let rhs ← Operand.compile names value
      if rhs = .param x then throw s!"guard compares '{name}' to itself"
      return .equal x rhs
    else throw s!"unknown guard parameter '{name}'"

def sameCase (g h : Guard k) : Bool :=
  g == h || match g, h with
    | .equal i (.param j), .equal a (.param b) => i == b && j == a
    | _, _ => false

def pretty (names : List String) : Guard names.length → String
  | .always => "all inputs"
  | .equal i (.lit w) => s!"when {names[i.val]} == {w.val}"
  | .equal i (.param j) => s!"when {names[i.val]} == {names[j.val]}"

end Guard

def Flow.under (f : Flow k) (g : Guard k) : Flow k :=
  match g with
  | .always => f
  | .equal .. => f.pass g.substArgs

variable {A B : Type} [Footprint A] [Footprint B] [Tagged A] [Tagged B]
  {a : A} {space : Nat} {xs : Vector Word k} {f : Flow k}

theorem Flow.Covers.under {g : Guard k} {r : Receipt a B space}
    (h : f.Covers xs r) (hg : g.active xs) : (f.under g).Covers xs r := by
  cases g with
  | always => exact h
  | equal i w =>
    apply Flow.Covers.pass
    rwa [Guard.subst_eq hg]

/-- The proof relates the checked caps to the dispatch-inclusive flow.
    Omitted caps still get the full inferred bound. -/
structure Certificate (flow : Flow k) where
  guard : Guard k
  grant : Option (Time k)
  extra : Option (Form k)
  frames : Option Nat
  grant_ok : ∀ cap ∈ grant, ∀ c args,
    (flow.under guard).summary.grant.eval c args ≤ (cap.pass guard.substArgs).eval c args
  extra_ok : ∀ cap ∈ extra, ∀ c args,
    (flow.under guard).summary.peak.eval c args ≤ ((Time.ofForm cap).pass guard.substArgs).eval c args
  frames_ok : ∀ n ∈ frames, (flow.under guard).summary.depth ≤ n

namespace Certificate

/-- No premise about the caller's other arguments, capacity, or exit. -/
theorem sound (cert : Certificate f) {r : Receipt a B space}
    (h : f.Covers xs r) (hg : cert.guard.active xs) :
    (∀ cap ∈ cert.grant, r.need ≤ cap.eval (cells a - 1) xs) ∧
    (∀ cap ∈ cert.extra, r.peak ≤ cap.eval (cells a - 1) xs) ∧
    (∀ n ∈ cert.frames, r.frames ≤ n) := by
  obtain ⟨grant, _, peak, _, depth⟩ := (h.under hg).summary
  refine ⟨fun cap hc => ?_, fun cap hc => ?_, fun n hn => Nat.le_trans depth (cert.frames_ok n hn)⟩
  · simpa only [Time.eval_pass, Guard.subst_eq hg] using
      Nat.le_trans grant (cert.grant_ok cap hc _ xs)
  · simpa only [Time.eval_pass, Time.eval_ofForm, Guard.subst_eq hg] using
      Nat.le_trans peak (cert.extra_ok cap hc _ xs)

private def checkCap (label : String) (names : List String) (g : Guard k)
    (bound : Upper k) (cap : Option (Time k)) :
    Except String (PLift (∀ x ∈ cap, ∀ c args, bound.eval c args ≤ (x.pass g.substArgs).eval c args)) := do
  match hc : cap with
  | none => return ⟨by simp [hc]⟩
  | some x =>
    let target := x.pass g.substArgs
    let some ⟨h⟩ := bound.check target
      | throw s!"{label}: {bound.failure target names}"
    return ⟨by simpa [hc, target] using h⟩

private def checkOne (names : List String) (flow : Flow names.length)
    (hint : OwnHint) (g : Guard names.length) : Except String (Certificate flow) := do
  let grant ← hint.grant.mapM (compileGrant names)
  let extra ← hint.extra.mapM (compileCap names)
  let price := (flow.under g).summary
  let ⟨hg⟩ ← checkCap "grant" names g price.grant grant
  let ⟨he⟩ ← checkCap "extra_cells" names g price.peak (extra.map Time.ofForm)
  let hf : PLift (∀ n ∈ hint.frames, price.depth ≤ n) ← match h : hint.frames with
    | none => pure ⟨by simp [h]⟩
    | some n => do
      if ok : price.depth ≤ n then pure ⟨by simpa [h] using ok⟩
      else throw s!"frames: need {price.depth}, cap {n}"
  return ⟨g, grant, extra, hint.frames, hg,
    fun cap hc => he _ (by simp [show extra = some cap from hc]), hf.down⟩

def checkAll (names : List String) (flow : Flow names.length) (hints : List OwnHint) :
    Except String (List (Certificate flow)) := do
  let mut result : List (Certificate flow) := []
  for hint in hints do
    let g ← Guard.compile names hint.guard
    if result.any (·.guard.sameCase g) then throw s!"duplicate proof clause for {g.pretty names}"
    let cert ← (checkOne names flow hint g).mapError fun err => s!"{g.pretty names}: {err}"
    result := cert :: result
  return result.reverse

end Certificate

/-- At the pool boundary every argument is available. Specialize all
    operands in one pass, independently of the published proof clauses. -/
def Flow.concrete (flow : Flow k) (args : Vector Word k) : Flow k :=
  flow.pass (args.map Operand.lit)

theorem Flow.Covers.concrete {r : Receipt a B space} (h : f.Covers xs r) :
    (f.concrete xs).Covers xs r := by
  apply Flow.Covers.pass
  have eq : (xs.map (Operand.lit (k := k))).map (Operand.read xs) = xs := by
    ext i hi
    simp [Operand.read]
  rwa [eq]

end V.Linear
