import V.LinearSpare

namespace V.Linear
open Owned

/-- A word condition published for one constructor, independent of the
    provider's implementation. -/
structure PublicFact (k : Nat) where
  exitName : String
  prefixTags : List Bool
  value : Operand k
  positive : Bool
  deriving DecidableEq

/-- All edges that could return this constructor must establish the
    condition. A path with unknown output tags is compatible with every exit. -/
structure ExitFact (flow : Flow k) extends PublicFact k where
  valid : ∀ edge ∈ (flow.toTag prefixTags).edges,
    value ∈ (if positive then edge.2.facts.positive else edge.2.facts.zero)

def ExitFact.publicData {flow : Flow k} (f : ExitFact flow) : PublicFact k := f.toPublicFact

def ExitFact.check (flow : Flow k) (exitName : String) (bs : List Bool)
    (value : Operand k) (positive : Bool) : Except String (ExitFact flow) := do
  if h : ∀ edge ∈ (flow.toTag bs).edges,
      value ∈ (if positive then edge.2.facts.positive else edge.2.facts.zero) then
    return ⟨⟨exitName, bs, value, positive⟩, h⟩
  else throw s!"cannot prove word condition on exit {exitName}"

private def valuesFor (facts : List (PublicFact k)) (bs : List Bool) (positive : Bool) :=
  (facts.filter fun f => f.prefixTags == bs && f.positive == positive).map PublicFact.value

/-- No information about incoming or outgoing storage is exported by
    a word condition. -/
def publicFactsOf (facts : List (PublicFact k)) (bs : List Bool) : Facts k where
  zero := valuesFor facts bs false
  positive := valuesFor facts bs true

def publicFacts {flow : Flow k} (facts : List (ExitFact flow)) (bs : List Bool) : Facts k :=
  publicFactsOf (facts.map ExitFact.publicData) bs

private theorem valuesFor_mem {flow : Flow k} {facts : List (ExitFact flow)}
    {bs : List Bool} {edge : Path × Effect k} (mem : edge ∈ (flow.toTag bs).edges)
    {positive : Bool} {value : Operand k}
    (hv : value ∈ valuesFor (facts.map ExitFact.publicData) bs positive) :
    value ∈ (if positive then edge.2.facts.positive else edge.2.facts.zero) := by
  simp only [valuesFor, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨_, ⟨⟨f, _, rfl⟩, rfl, rfl⟩, rfl⟩ := hv
  exact f.valid edge mem

theorem publicFacts_hold {flow : Flow k} {A B : Type} [Footprint A] [Footprint B]
    [Tagged A] [Tagged B] {x : A} {s : Nat} {xs : Vector Word k} {r : Receipt x B s}
    (facts : List (ExitFact flow)) {bs : List Bool} {payload : Tags}
    (h : flow.Covers xs r) (eq : tags r.out = Tags.prepend bs payload) (before after : Nat) :
    (publicFacts facts bs).Holds xs before after := by
  obtain ⟨p, e, mem, _, _, tests⟩ := h.toTag eq
  refine ⟨fun a ha => tests.1 a ?_, fun a ha => tests.2.1 a ?_, ?_⟩
  · exact valuesFor_mem (facts := facts) (positive := false) mem ha
  · exact valuesFor_mem (facts := facts) (positive := true) mem ha
  · simp [publicFacts, publicFactsOf]

/-- Public resource bounds for one constructor. Storage caps are affine. -/
structure ExitBudget (k : Nat) where
  exitName : String
  prefixTags : List Bool
  grant : Option (Time k)
  extra : Option (Form k)
  frames : Option Nat

structure CheckedBudget (flow : Flow k) extends ExitBudget k where
  valid : ∃ cert : Certificate (flow.toTag prefixTags), cert.guard = .always ∧
    cert.grant = grant ∧ cert.extra = extra ∧ cert.frames = frames

namespace CheckedBudget

def check (names : List String) (flow : Flow names.length) (exitName : String)
    (bs : List Bool) (hint : OwnHint) : Except String (CheckedBudget flow) := do
  let [cert] ← Certificate.checkAll names (flow.toTag bs) [hint]
    | throw "expected one resource certificate for this exit"
  if hg : cert.guard = .always then
    return ⟨⟨exitName, bs, cert.grant, cert.extra, cert.frames⟩, cert, hg, rfl, rfl, rfl⟩
  else throw "exit resource bounds must hold for all inputs"

theorem sound {flow : Flow k} {A B : Type} [Footprint A] [Footprint B]
    [Tagged A] [Tagged B] {x : A} {s : Nat} {xs : Vector Word k} {r : Receipt x B s}
    (b : CheckedBudget flow) {payload : Tags} (h : flow.Covers xs r)
    (eq : tags r.out = Tags.prepend b.prefixTags payload) :
    (∀ cap ∈ b.grant, r.need ≤ cap.eval (cells x - 1) xs) ∧
    (∀ cap ∈ b.extra, r.peak ≤ cap.eval (cells x - 1) xs) ∧
    (∀ n ∈ b.frames, r.frames ≤ n) := by
  obtain ⟨cert, hg, grant, extra, frames⟩ := b.valid
  rw [← grant, ← extra, ← frames]
  exact cert.sound (h.toTag eq) (by rw [hg]; rfl)

end CheckedBudget
end V.Linear
