import V.Summary
import V.BoundSearch

namespace V

structure Entry extends Summary where
  name : String

def lookup (env : List Entry) (name : String) : Option Entry :=
  env.find? (·.name == name)

/-- Independent of costs, resolution must preserve the command tree and bind each
    call to the earlier declaration with that name. -/
inductive Resolves (env : List Entry) : Cmd → Code → Prop where
  | skip : Resolves env .skip .skip
  | inc : Resolves env .inc .inc
  | dec : Resolves env .dec .dec
  | seq : Resolves env a x → Resolves env b y → Resolves env (.seq a b) (.seq x y)
  | repeatN : Resolves env a x → Resolves env (.repeatN a) (.repeatN x)
  | ifZero : Resolves env z x → Resolves env p y → Resolves env (.ifZero z p) (.ifZero x y)
  | call (e : Entry) : lookup env name = some e → Resolves env (.call name) (.call e.code)

def inferCmd (env : List Entry) (cmd : Cmd) :
    Except String {s : Summary // Resolves env cmd s.code} :=
  match cmd with
  | .skip => .ok ⟨.skip, .skip⟩
  | .inc => .ok ⟨.inc, .inc⟩
  | .dec => .ok ⟨.dec, .dec⟩
  | .seq a b => do
    let x ← inferCmd env a
    let y ← inferCmd env b
    return ⟨x.val.seq y.val, .seq x.property y.property⟩
  | .repeatN body => do
    let a ← inferCmd env body
    return ⟨a.val.repeatN, .repeatN a.property⟩
  | .ifZero z p => do
    let x ← inferCmd env z
    let y ← inferCmd env p
    return ⟨x.val.ifZero y.val, .ifZero x.property y.property⟩
  | .call name =>
    match h : lookup env name with
    | none => .error s!"unknown function '{name}' (calls require an earlier declaration)"
    | some e => .ok ⟨e.toSummary.call, .call e h⟩

def Contract.request : Contract → Option (Bool × Cases)
  | .infer => none
  | .exact c => some (true, .pure c)
  | .atMost c => some (false, .pure c)
  | .exactCases z p => some (true, ⟨z, p⟩)
  | .atMostCases z p => some (false, ⟨z, p⟩)

def Contract.matchesSummary (contract : Contract) (s : Summary) : Prop :=
  ∀ req, contract.request = some req → (s.precise, s.bound) = req

/-- Checking weakens the public interface only when explicitly requested. -/
def certify (s : Summary) (contract : Contract) :
    Except String {t : Summary // t.code = s.code ∧ contract.matchesSummary t} :=
  match req : contract.request with
  | none => .ok ⟨{ s with
      receipt := s.deriveReceipt.map Receipt.normalize
      bound := s.bound.normalize
      sound := fun n x => by rw [Cases.eval_normalize]; exact s.sound n x
    }, rfl, by simp [Contract.matchesSummary, req]⟩
  | some (true, c) =>
    if hp : s.precise = true then
      if h : s.bound.le c && c.le s.bound then
        .ok ⟨{ s with
          receipt := s.deriveReceipt.map Receipt.normalize
          precise := true
          bound := c
          sound := fun n x => by
            obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
            have eq := ((s.sound n x).2 hp).trans
              (Nat.le_antisymm (Cases.le_sound hl n x) (Cases.le_sound hr n x))
            exact ⟨Nat.le_of_eq eq, fun _ => eq⟩
        }, rfl, by simp [Contract.matchesSummary, req]⟩
      else .error s!"declared exact {c.pretty}, inferred exact {s.bound.pretty}"
    else .error s!"exact cost unavailable from the current path or call bounds (inferred at_most {s.bound.pretty})"
  | some (false, c) => do
    let ⟨proof⟩ ← s.bound.proveBound c
    return ⟨s.weaken c proof, rfl, by simp [Contract.matchesSummary, req, Summary.weaken]⟩

/-- A caller may reserve more capacity than the implementation needs. -/
def checkFrames (s : Summary) (cap : Nat) :
    Except String {t : Summary // t.code = s.code ∧ t.frames = cap ∧
      t.precise = s.precise ∧ t.bound = s.bound} :=
  if h : s.frames ≤ cap then
    .ok ⟨{ s with frames := cap, safe := Nat.le_trans s.safe h }, rfl, rfl, rfl, rfl⟩
  else .error s!"declared frames {cap}, required {s.frames}"

/-- The requested receipt is an independent postcondition. Checking it against
    the original derivation allows an explicit receipt with an opaque budget. -/
def checkSpent (s : Summary) (c : Cases) : Except String {r : Receipt s.code // r.cost = c} := do
  let some r := s.deriveReceipt
    | throw "cannot establish exact work from the returned register"
  if h : r.cost.le c && c.le r.cost then
    return ⟨⟨c, fun n x => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [r.exactCost]
      exact Nat.le_antisymm (Cases.le_sound ha _ _) (Cases.le_sound hb _ _)⟩, rfl⟩
  else throw s!"declared spent {c.pretty}, inferred spent {r.cost.pretty}"

def Implements (env : List Entry) (d : Decl) (e : Entry) : Prop :=
  e.name = d.name ∧ lookup env d.name = none ∧ Resolves env d.body e.code ∧
  d.contract.matchesSummary e.toSummary ∧ (∀ f, d.frames = some f → e.frames = f) ∧
  ∀ z p, d.spent = some (z,p) → ∀ n x,
    e.code.work n x = Cases.eval ⟨z,p⟩ n (e.code.effect n x)

def checkDecl (env : List Entry) (d : Decl) :
    Except String {e : Entry // Implements env d e} := do
  if fresh : lookup env d.name = none then
    let s ← inferCmd env d.body
    let t ← certify s.val d.contract
    let u ← checkFrames t.val (d.frames.getD t.val.frames)
    have same := u.property.1.trans t.property.1
    have resolved : Resolves env d.body u.val.code := same.symm ▸ s.property
    have stepOk : d.contract.matchesSummary u.val := by
      intro req h
      rw [u.property.2.2.1, u.property.2.2.2]
      exact t.property.2 req h
    have capOk : ∀ f, d.frames = some f → u.val.frames = f := by
      intro f h
      rw [u.property.2.1, h]
      rfl
    match hs : d.spent with
    | none => return ⟨⟨u.val, d.name⟩, rfl, fresh, resolved, stepOk, capOk, by simp [hs]⟩
    | some (z,p) =>
      let r ← checkSpent s.val ⟨z,p⟩
      have bill : ∀ n x, u.val.code.work n x =
          Cases.eval ⟨z,p⟩ n (u.val.code.effect n x) := by
        intro n x
        rw [same, r.val.exactCost, r.property]
      let v := { u.val with receipt := some ⟨⟨z,p⟩, bill⟩ }
      return ⟨⟨v, d.name⟩, rfl, fresh, resolved, stepOk, capOk, by
        intro a b h
        rw [hs] at h
        cases h
        exact bill⟩
  else throw s!"duplicate declaration '{d.name}'"

def checkFrom (env : List Entry) : List Decl → Except String (List Entry)
  | [] => .ok env.reverse
  | d :: ds =>
    match checkDecl env d with
    | .error err => .error s!"in {d.name}: {err}"
    | .ok e => checkFrom (e.val :: env) ds

def check := checkFrom []

end V
