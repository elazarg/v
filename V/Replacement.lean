import Init.ShareCommon
import V.LinearComposition
import V.CappedReplacement
import V.FixedReplacement
import V.WordAffine

namespace V.Linear

-- Compare the data used by contract calls. Never compare summaries or
-- infer an absent promise from today's implementation.
deriving instance DecidableEq for Form, Potential.Budget, Time, Caps, ExitBudget, Interface

namespace Interface

/-- Changing the allowance cannot change the receipt seen by a client. -/
private theorem withProgress {p : Body k a b} {d : Interface k} (ok : d.Conforms p)
    (r : Form k) (ready : p.Ready r) :
    (Interface.mk d.grant d.extra d.frames d.debit d.growth d.visible d.measures
      d.conditions d.budgets (some r) d.amortized).Conforms p :=
  ⟨ok.accepts, by intro t ht; cases Option.mem_some_iff.mp ht; exact ready, ok.amortized_ok⟩

private def difference (d e : Interface k) : String := Id.run do
  if d.grant ≠ e.grant then return "grant"
  if d.extra ≠ e.extra then return "extra_cells"
  if d.frames ≠ e.frames then return "frames"
  if d.debit ≠ e.debit then return "net_debit"
  if d.growth ≠ e.growth then return "growth"
  if d.amortized ≠ e.amortized then return "amortized budget"
  if d.visible ≠ e.visible then return "exit visibility"
  if d.measures ≠ e.measures then return "spare or measure guarantees"
  if d.conditions ≠ e.conditions then return "exit implications"
  for old in d.budgets do
    if old ∉ e.budgets then return s!"budget on {old.exitName}"
  return "exit budgets"

/-- Keep exactly the same compiled receipt clauses. A candidate may
    require fewer free cells, provided that it *publishes* this fact. -/
def admitReplacement (d e : Interface k) {q : Body k a b} (ok : e.Conforms q)
    {r : Form k} (wanted : d.progress = some r) (names : List String) :
    Except String (PLift (d.Conforms q)) := do
  match ht : e.progress with
  | none => throw s!"missing published progress with {r.pretty names} free_cells"
  | some t =>
    if fits : t.dominated r then
      if same : d = { e with progress := d.progress } then
        return ⟨by
          rw [same, wanted]
          exact withProgress ok r ((ok.ready t ht).weaken (Form.eval_le_of_dominated fits))⟩
      else throw s!"different {difference d e} in the published contract"
    else
      throw s!"cannot prove published progress with {r.pretty names} free_cells from {t.pretty names}"

end Interface

/-- The implementor may change code and private estimates. Both calls now
    carry proofs against the very same public declaration. -/
structure Replacement (k : Nat) (a b : Port) where
  spec : Interface k
  allowance : Form k
  published : spec.progress = some allowance
  original : Body k a b
  candidate : Body k a b
  before : spec.Conforms original
  after : spec.Conforms candidate

theorem Replacement.portable (c : Replacement k a b) (args : Vector (Operand j) k) :
    Code.PortableAt (c.spec.link c.original c.before.accepts args)
      (c.spec.link c.candidate c.after.accepts args) (c.allowance.pass args) :=
  Code.PortableAt.link c.before c.after c.published args

namespace Replacement

/-- A port records the representation and constructor names, but not who
    can match it or the names of its measures. Visit each reachable type
    once, including those below a product or an opaque result. Types may
    refer only to earlier declarations. -/
private def checkVocabulary (types other : List LinearType) (roots : List String) :
    Except String Unit := do
  let mut needed := Std.HashSet.ofList roots
  for t in types.reverse do
    if needed.contains t.name then
      let some u := other.find? (·.name == t.name) | throw s!"missing type '{t.name}'"
      unless t.publicCases == u.publicCases do throw s!"changed constructor visibility for '{t.name}'"
      unless t.cases == u.cases do throw s!"changed constructors or payloads for '{t.name}'"
      for m in t.measures do
        unless u.measures.any (fun n => n.name == m.name && n.path == m.path && n.source == m.source) do
          throw s!"missing or changed measure '{t.name}.{m.name}'"
      for (_, shape) in t.cases do
        for name in shape.names do needed := needed.insert name

structure Provider (k : Nat) (a b : Port) where
  body : Body k a b
  spec : Interface k
  ok : spec.Conforms body

def provide (f : Function) (types : List LinearType) :
    Except String (Provider f.decl.params.length f.input f.output) := do
  let ⟨spec, ok⟩ ← f.interface (f.output.publicExits types)
  return ⟨f.body.charge 1, spec, ok⟩

def compare (p q : Provider k a b) (names : List String) :
    Except String (Replacement k a b) := do
  match h : p.spec.progress with
  | none => throw "reference needs an explicit progress allowance"
  | some r =>
    let ⟨after⟩ ← p.spec.admitReplacement q.spec q.ok h names
    return ⟨p.spec, r, h, p.body, q.body, p.ok, after⟩

/-- Independently linked libraries have separate copies of their type
    graphs. Restore sharing before using the usual port equality proof.
    Otherwise doubling a field at every level costs exponential time. -/
def samePort (p q : Port) : Decidable (p = q) :=
  let pair := ShareCommon.shareCommon' (p, q)
  Port.same pair.1 pair.2

def check (f g : Function) (types other : List LinearType) :
    Except String (Replacement f.decl.params.length f.input f.output) := do
  unless f.decl.name == g.decl.name do throw "different function names"
  checkVocabulary types other (f.decl.input.names ++ f.decl.output.names)
  let p ← provide f types
  let q ← provide g other
  letI : DecidableEq Port := samePort
  if arity : g.decl.params.length = f.decl.params.length then
    if input : g.input = f.input then
      if output : g.output = f.output then
        compare p (arity ▸ input ▸ output ▸ q) f.decl.params
      else throw s!"expected output '{f.output.name}', found '{g.output.name}'"
    else throw s!"expected input '{f.input.name}', found '{g.input.name}'"
  else throw s!"expected {f.decl.params.length} word parameters, found {g.decl.params.length}"

end Replacement
end V.Linear

namespace V.Borrow.Table

/-- A published result promise must survive the swap, including across
    separately compiled clients. A private estimate is insufficient. -/
def preservesCap (reference candidate : Option Nat) : Bool :=
  match reference, candidate with
  | none, _ => true
  | some a, some b => b ≤ a
  | some _, none => false

def preservesFormula {k j : Nat} (arity : j = k) (f : Option (WordTerm k))
    (g : Option (WordTerm j)) : Bool :=
  match f, g with
  | none, _ => true
  | some a, some b => a.same (cast (congrArg WordTerm arity) b)
  | some _, none => false

theorem preservesFormula.refl (f : Option (WordTerm k)) : preservesFormula rfl f f := by
  cases f <;> simp [preservesFormula]

private theorem same_formula {k j : Nat} (arity : j = k) {a : WordTerm k}
    {g : Option (WordTerm j)} (ok : preservesFormula arity (some a) g)
    (xs : Vector Word k) :
    ∃ b, g = some b ∧ a.eval xs = b.eval (xs.cast arity.symm) := by
  subst j
  cases g with
  | none => contradiction
  | some b =>
    simp [preservesFormula] at ok
    exact ⟨b, rfl, WordTerm.same_sound ok xs⟩

structure WordReplacement (reference candidate : WordCode) : Prop where
  arity : candidate.params.length = reference.params.length
  price : candidate.cost ≤ reference.cost
  data : preservesCap reference.resultCap candidate.resultCap
  formula : preservesFormula arity reference.resultEq candidate.resultEq

/-- An exact public contract upgrades admission to equality of the returned
    words. The two paths may still have different charges. -/
theorem WordReplacement.same_result {f g : WordCode} {t : WordTerm f.params.length} (h : WordReplacement f g)
    (published : f.resultEq = some t) (xs : Vector Word f.params.length) :
    f.read xs = g.read (xs.cast h.arity.symm) := by
  have ok := h.formula
  rw [published] at ok
  obtain ⟨b, hb, same⟩ := same_formula h.arity ok xs
  exact (f.correct t published xs).trans (same.trans (g.correct b hb _).symm)

theorem WordReplacement.result_le {f g : WordCode} (h : WordReplacement f g)
    (promise : f.resultCap = some cap) (xs : Vector Word g.params.length) :
    (g.run xs).val.val ≤ cap := by
  have ok := h.data
  have valid := g.within xs
  cases eq : g.resultCap <;> simp [preservesCap, promise, eq] at ok valid
  exact Nat.le_trans valid ok

theorem WordReplacement.call_le {f g : WordCode} (h : WordReplacement f g)
    (name : String) (args : List Expr) :
    (Expr.invoke name args (some g)).cost ≤ (Expr.invoke name args (some f)).cost :=
  Nat.add_le_add_left h.price (Expr.argsCost args)

/-- Even a more expensive realized path fits the original call price.
    Argument evaluation may itself include early returns. -/
theorem WordReplacement.spent_le {price : Nat} {f g : WordCode} (h : WordReplacement f g)
    (args : Timed (Vector Word f.params.length) price) :
    (args.bind fun xs => g.run (xs.cast h.arity.symm)).spent ≤ price + f.cost :=
  Nat.le_trans (Timed.paid _) (Nat.add_le_add_left h.price _)

def WordReplacement.check (f g : WordCode) : Except String (PLift (WordReplacement f g)) := do
  if arity : g.params.length = f.params.length then
    if price : g.cost ≤ f.cost then
      if data : preservesCap f.resultCap g.resultCap then
        if eq : preservesFormula arity f.resultEq g.resultEq then
          return ⟨⟨arity, price, data, eq⟩⟩
        else throw s!"candidate must preserve result == {(f.resultEq.map (·.render f.params)).getD ""}"
      else throw s!"candidate must publish result <= {f.resultCap.getD (radix - 1)} or tighter"
    else throw s!"cannot prove {g.cost} ≤ {f.cost} steps"
  else throw s!"expected {f.params.length} word parameters, found {g.params.length}"

/-- Select dependencies explicitly. Unrelated helpers may be added,
    removed or renamed without changing the requested boundary. -/
def replacements (reference candidate : Table) (names : List String) :
    Except String (List String) := do
  if names.isEmpty then throw "select at least one function after the reference library"
  unless names.Nodup do throw "duplicate function in replacement check"
  names.mapM fun name => do
    if ModuleName.isPrivate name then throw "replacement requires a public function"
    let success := s!"verified {name} against reference contract"
    if let some (_, f) := reference.words.find? (·.1 == name) then
      let some (_, g) := candidate.words.find? (·.1 == name)
        | throw s!"candidate has no word function '{name}'"
      let _ ← (WordReplacement.check f g).mapError fun err => s!"in {name}: {err}"
      let post := (f.resultCap.map fun n => s!", result <= {n}").getD ""
      let eq := (f.resultEq.map fun t => s!", result == {t.render f.params}").getD ""
      return s!"{success}, word body {g.cost} ≤ {f.cost} steps{post}{eq}"
    if let some f := reference.owners.find? (·.decl.name == name) then
      let some g := candidate.owners.find? (·.decl.name == name)
        | throw s!"candidate has no owning function '{name}'"
      let c ← (Linear.Replacement.check f g reference.types candidate.types).mapError fun err =>
        g.decl.source.addContext s!"in {name}: {err}"
      return s!"{success}, progress with {c.allowance.pretty f.decl.params} free_cells"
    if let some f := reference.functions.find? (·.decl.name == name) then
      let some g := candidate.functions.find? (·.decl.name == name)
        | throw s!"candidate has no single-array function '{name}'"
      Fixed.checkSingle f g |>.mapError fun err => g.decl.source.addContext s!"in {name}: {err}"
      return s!"{success}, fixed edit within work and frame bounds"
    let some f := reference.streams.find? (·.decl.name == name)
      | throw s!"reference has no public function '{name}'"
    let some g := candidate.streams.find? (·.decl.name == name)
      | throw s!"candidate has no function with shared readers '{name}'"
    if f.fixed.isSome then
      Fixed.checkShared f g |>.mapError fun err => g.decl.source.addContext s!"in {name}: {err}"
      return s!"{success}, fixed edit within work and frame bounds"
    let _ ← (Capped.Replacement.check f g).mapError fun err =>
      g.decl.source.addContext s!"in {name}: {err}"
    return s!"{success}, same capped stream receipt"

end V.Borrow.Table
