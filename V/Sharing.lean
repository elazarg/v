import V.Lowering

namespace V.Sharing

/-- A source declaration paired with a target summary of the same register effect. -/
structure PricedEntry where
  source : Entry
  target : Summary
  sameEffect : ∀ n, target.code.effect n = source.code.effect n

/-- A priced target has the source result under its own resource contract.
    The same execution also satisfies any returned-register receipt it exports. -/
theorem PricedEntry.guarantee (e : PricedEntry) (n x reserve frames : Nat)
    (h : e.target.frames ≤ frames) :
    let fuel := e.target.bound.eval n x + reserve
    let y := e.source.code.effect n x
    ∃ left, e.target.code.runStack n frames x fuel = some (y, left) ∧
      reserve ≤ left ∧ (e.target.precise → left = reserve) ∧
      ∀ r : Receipt e.target.code, left + r.cost.eval n y = fuel := by
  intro fuel y
  obtain ⟨slack, run, _, exactCost⟩ := e.target.guarantee n x reserve
  have success : e.target.code.runStack n frames x fuel = some (y, slack + reserve) := by
    rw [Code.runStack_eq (Nat.le_trans e.target.safe h)]
    rw [e.sameEffect] at run
    exact run
  exact ⟨_, success, by omega, fun hp => by rw [exactCost hp, Nat.zero_add],
    fun r => r.balance success⟩

private def lookupTarget (env : List PricedEntry) (name : String) : Option PricedEntry :=
  env.find? (fun e => e.source.name == name)

private theorem lookup_source (env : List PricedEntry) (name : String) :
    lookup (env.map PricedEntry.source) name = (lookupTarget env name).map PricedEntry.source := by
  induction env with
  | nil => rfl
  | cons e env ih =>
    simp only [lookup, lookupTarget, List.map_cons, List.find?_cons] at *
    split <;> simp_all

/-- Traverse the source syntax and reuse the already lowered target at each call. -/
private def lowerCmd (backend : Backend) (env : List PricedEntry) (cmd : Cmd) :
    Except String {t : Summary // ∀ src, Resolves (env.map PricedEntry.source) cmd src →
      ∀ n, t.code.effect n = src.effect n} :=
  match cmd with
  | .skip => .ok ⟨.skip, by
    intro _ h n
    cases h
    rfl⟩
  | .inc => .ok ⟨backend.inc, by
    intro _ h
    cases h
    exact backend.inc_ok⟩
  | .dec => .ok ⟨backend.dec, by
    intro _ h
    cases h
    exact backend.dec_ok⟩
  | .seq a b => do
    let x ← lowerCmd backend env a
    let y ← lowerCmd backend env b
    return ⟨x.val.seq y.val, by
      intro _ h n
      cases h with
      | seq hx hy =>
        change y.val.code.effect n ∘ x.val.code.effect n = _
        rw [x.property _ hx n, y.property _ hy n]
        rfl⟩
  | .repeatN body => do
    let x ← lowerCmd backend env body
    return ⟨x.val.repeatN, by
      intro _ h n
      cases h with
      | repeatN hx => exact congrArg (fun effect => Action.iter effect n) (x.property _ hx n)⟩
  | .ifZero z p => do
    let x ← lowerCmd backend env z
    let y ← lowerCmd backend env p
    return ⟨x.val.ifZero y.val, by
      intro _ h n
      cases h with
      | ifZero hx hy =>
        simp only [Summary.ifZero, Code.effect]
        rw [x.property _ hx n, y.property _ hy n]⟩
  | .call name =>
    match h : lookupTarget env name with
    | none => .error s!"unknown function '{name}' (calls require an earlier declaration)"
    | some e =>
      .ok ⟨if backend.inlineCalls then e.target else e.target.call, by
        intro _ resolved n
        cases resolved with
        | call source hsource =>
          rw [lookup_source, h] at hsource
          cases hsource
          cases backend.inlineCalls <;> exact e.sameEffect n⟩

/-- The checker returns entries in declaration order. Recover that ordering
    once in the proof, without resolving or checking any body a second time. -/
private theorem suffix {env ds out} (h : Checked env ds out) :
    ∃ es, out = env.reverse ++ es ∧ es.length = ds.length := by
  induction h with
  | done => exact ⟨[], by simp, rfl⟩
  | @step env d e ds out _ _ ih =>
    obtain ⟨es, h, len⟩ := ih
    exact ⟨e :: es, by simpa using h, by simp [len]⟩

private theorem uncons {env d ds e es}
    (h : Checked env (d :: ds) (env.reverse ++ e :: es)) :
    Implements env d e ∧ Checked (e :: env) ds ((e :: env).reverse ++ es) := by
  cases h with
  | @step _ _ e' _ _ impl tail =>
    obtain ⟨rest, eq, _⟩ := suffix tail
    have aligned : e :: es = e' :: rest :=
      List.append_cancel_left (as := env.reverse) (by simpa using eq)
    have same := (List.cons.inj aligned).1
    subst e'
    exact ⟨impl, by simpa using tail⟩

private def lowerFrom (backend : Backend) (env : List PricedEntry) :
    (ds : List Decl) → (es : List Entry) →
    Checked (env.map PricedEntry.source) ds ((env.map PricedEntry.source).reverse ++ es) →
    Except String (List PricedEntry)
  | [], [], _ => .ok env.reverse
  | d :: ds, e :: es, checked => do
    let facts := uncons checked
    let context := fun (message : String) => s!"in {d.name}: {message}"
    let target ← (lowerCmd backend env d.body).mapError context
    let normalized ← (certify target.val .infer).mapError context
    let pair : PricedEntry := ⟨e, normalized.val, fun n => by
      rw [normalized.property.1]
      exact target.property _ facts.1.2.2.1 n⟩
    lowerFrom backend (pair :: env) ds es facts.2
  | [], _ :: _, h | _ :: _, [], h => by
    exfalso
    obtain ⟨rest, eq, len⟩ := suffix h
    simp at eq
    subst rest
    simp at len

private def prepare (decls : List Decl) : Except String {es : List Entry // Checked [] decls es} :=
  match h : check decls with
  | .ok entries => .ok ⟨entries, (check_sound h).1⟩
  | .error message => .error message

/-- Check source contracts once. Calls reuse earlier target summaries. -/
def checkAndLower (backend : Backend) (decls : List Decl) : Except String (List PricedEntry) := do
  let source ← prepare decls
  lowerFrom backend [] decls source.val source.property

/-- A selected lowering with certificates for the requested target interface. -/
structure CertifiedPrice (contract : Contract) (frames : Option Nat) where
  mode : String
  inferred : PricedEntry
  target : Summary
  sameEffect : ∀ n, target.code.effect n = inferred.source.code.effect n
  steps : contract.matchesSummary target
  capacity : ∀ cap, frames = some cap → target.frames = cap

def certifyPrice (mode : String) (entry : PricedEntry) (contract : Contract)
    (frames : Option Nat) : Except String (CertifiedPrice contract frames) := do
  let priced ← (certify entry.target contract).mapError (s!"target budget failed: " ++ ·)
  match requested : frames with
  | none =>
    return ⟨mode, entry, priced.val, fun n => by rw [priced.property.1, entry.sameEffect],
      priced.property.2, by simp [requested]⟩
  | some capacity =>
    let capped ← (checkFrames priced.val capacity).mapError (s!"target frame budget failed: " ++ ·)
    let ⟨code, frameCount, precise, bound⟩ := capped.property
    return ⟨mode, entry, capped.val, fun n => by rw [code, priced.property.1, entry.sameEffect],
      fun req h => by rw [precise, bound]; exact priced.property.2 req h,
      fun _ h => frameCount.trans (Option.some.inj (requested.symm.trans h))⟩

/-- Search candidates in order. Source declarations are checked independently
    of target budgets, and preflight sees the checked source before selection. -/
def search (candidates : List (String × Backend)) (decls : List Decl) (name : String)
    (contract : Contract) (frames : Option Nat)
    (preflight : List Entry → Except String Unit := fun _ => .ok ()) :
    Except String (CertifiedPrice contract frames) := do
  let source ← prepare decls
  preflight source.val
  let mut failures := []
  for (mode, backend) in candidates do
    let entries ← lowerFrom backend [] decls source.val source.property
    let some entry := lookupTarget entries name | throw s!"unknown function: {name}"
    match certifyPrice mode entry contract frames with
    | .ok result => return result
    | .error message => failures := s!"{mode}: {message}" :: failures
  if failures.isEmpty then
    throw "no target backends supplied"
  else
    throw s!"no certified target for '{name}':\n{String.intercalate "\n" failures.reverse}"

end V.Sharing
