import V.Visit
import V.Linear
import V.BoundSearch

namespace V.Borrow

/-- A fixed helper exports a stronger postcondition. Its return gives the
    caller the exact same length and capacity, even through a padded bound. -/
inductive Routine (k : Nat) (r : Bool) where
  | fixed (body : Tail k false r)
  | growing (body : Program k r)

def Routine.code : Routine k r → Program k r
  | .fixed p => .plain p
  | .growing p => p

/-- A final call preserves the child's storage effect. A word return pays
    one exit tick in addition to the argument and invocation charges. -/
def Routine.forward (callee : Routine j r) (cost : Nat)
    (pass : Vector Word k → Vector Word j) (dispatch : Nat := 1) : Routine k r :=
  match callee with
  | .fixed p => .fixed (.forward p (cost + r.toNat) pass dispatch)
  | .growing p => .growing (.forward p (cost + r.toNat) pass dispatch)

/-- A word call returns its result or returns the unchanged owner on refusal.
    Each alternative preserves the work/refund equation. -/
theorem Routine.word_receipt (p : Routine k true) (b : Buffer)
    (args : Vector Word k) (space : Nat) :
    let out := p.code.run b args space
    out.work + out.refund = p.code.bound.eval b.data.size ∧
      ((out.full = false ∧ ∃ x, out.result.word? = some x) ∨
       (out.full = true ∧ out.result.word? = none ∧ out.after = b ∧ out.scratch = 0)) := by
  intro out
  refine ⟨out.accounted, ?_⟩
  unfold Outcome.full
  cases h : out.result with
  | ok value =>
    cases value with
    | word x => exact .inl ⟨rfl, x, rfl⟩
  | full => exact .inr ⟨rfl, rfl, out.unchanged (by rw [h]; rfl)⟩

/-- Fixed routines have a stronger postcondition even at padded budgets. -/
theorem Routine.fixed_receipt (tail : Tail k false r) (b : Buffer)
    (args : Vector Word k) (space : Nat) :
    let out := (Routine.fixed tail).code.run b args space
    out.full = false ∧ out.scratch = 0 ∧ out.after.data.size = b.data.size ∧
      out.after.capacity = b.capacity := by
  let sub := tail.run b args (by simp)
  have len := sub.length
  simp only [Bool.toNat_false, Nat.add_zero] at len
  exact ⟨rfl, rfl, Nat.le_antisymm len.2 len.1, sub.capacity⟩

private def Routine.publish (r : Routine k result) (c : Cost)
    (h : ∀ n, r.code.bound.eval n ≤ c.eval n) : Routine k result :=
  match r with
  | .fixed p => .fixed (p.exportBound c h)
  | .growing p => .growing (p.exportBound c h)

structure Function where
  decl : ArrayFn
  impl : Routine decl.params.length decl.returnsWord
  visit : Option (Visit decl.params.length) := none

def Function.code (f : Function) := f.impl.code

structure Table where
  functions : List Function := []
  streams : List StreamFn := []
  owners : List Linear.Function := []
  types : List LinearType := []
  dispatch : Nat := 1
  words : List (String × WordCode) := []

/-- Alternative cost derivations share the same statement compiler. -/
inductive LoopRule where
  | firstVisit
  | allVisits

def LoopRule.apply (rule : LoopRule) (body : Body k r) : Body k r :=
  match rule with
  | .firstVisit => body
  | .allVisits => { body with stops := false, returns := by simp }

/-- Normalize once at a declaration boundary to keep repeated calls cheap. -/
def Routine.normalize (impl : Routine k r) : Routine k r :=
  match impl with
  | .fixed p => .fixed (p.reprice p.bound.normalize fun n =>
      Nat.le_of_eq (Cost.eval_normalize _ n).symm)
  | .growing p => .growing (p.reprice p.bound.normalize p.spareBound.normalize
      (fun n => Nat.le_of_eq (Cost.eval_normalize _ n).symm)
      (fun b args space room => by
        rw [Cost.eval_normalize]
        exact p.sparePaid b args space room))

/-- Keep search policy outside statement elaboration. A candidate can
    publish a requested interface only with evidence valid at every length. -/
def Routine.choose (build : LoopRule → Except String (Routine k r)) (budget : Option Cost) :
    Except String (Routine k r) := do
  let impl ← build .firstVisit
  match budget with
  | none => return impl.normalize
  | some bound =>
    if let some proof := impl.code.bound.proveBound bound then
      return impl.publish bound proof.sound
    -- A uniform first-visit limit can overcharge the empty input.
    if bound.eval 0 < impl.code.bound.eval 0 then
      let general ← build .allVisits
      if let some proof := general.code.bound.proveBound bound then
        return general.publish bound proof.sound
      if general.code.bound.eval 0 != impl.code.bound.eval 0 then
        throw s!"first visit: {impl.code.bound.boundFailure bound}\nall visits: {general.code.bound.boundFailure bound}"
    throw (impl.code.bound.boundFailure bound)

/-- A pool or target quote knows the allocation at entry. Always keep
    the public ceiling available if it beats the specialized estimate. -/
def Program.entryCost (p : Program k r) (len capacity : Nat) :=
  if len < capacity then min (p.bound.eval len) (p.spareBound.eval len)
  else p.bound.eval len

theorem Program.entryPaid (p : Program k r) (b : Buffer) (args : Vector Word k) (space : Nat) :
    (p.run b args space).work ≤ p.entryCost b.data.size b.capacity := by
  have paid := (p.run b args space).paid
  unfold entryCost
  split
  · exact Nat.le_min.mpr ⟨paid, p.sparePaid b args space (by assumption)⟩
  · exact paid

/-- Pool preflight and concrete target quotes use the same entry values.
    A fixed helper prices visits against the initialized length. A growing
    helper can instead use the guarantee for a spare capacity slot. -/
def Function.entryCost (f : Function) (len capacity : Nat)
    (words : Vector Word f.decl.params.length) : Nat :=
  match f.impl with
  | .fixed p => p.quote len words
  | .growing p => p.entryCost len capacity

theorem Function.entryPaid (f : Function) (b : Buffer)
    (words : Vector Word f.decl.params.length) (space : Nat) :
    (f.code.run b words space).work ≤ f.entryCost b.data.size b.capacity words := by
  rcases f with ⟨decl, p | p, visit⟩
  · exact p.quotePaid b words (by simp)
  · exact p.entryPaid b words space

theorem Function.entryCost_le (f : Function) (len capacity : Nat)
    (words : Vector Word f.decl.params.length) :
    f.entryCost len capacity words ≤ f.code.entryCost len capacity := by
  rcases f with ⟨decl, p | p, visit⟩
  · simpa [entryCost, code, Routine.code, Program.entryCost, Program.plain] using p.quote_le len words
  · exact Nat.le_refl _

private def Routine.effect (names : List String) (sizeName : String) : Routine k r → String
  | .fixed p =>
    let fixed := s!"length {sizeName} capacity unchanged"
    match p.wordBound with
    | none => fixed
    | some price =>
      s!"{fixed} with_words steps at_most {price.val.prettyWith names sizeName}"
  | .growing p => s!"length {sizeName}..{sizeName}+1 may reserve when_spare steps at_most {p.spareBound.prettyAt sizeName}"

def Function.summary (f : Function) : String :=
  let sizeName := if f.decl.params.contains "n" then "n(array)" else "n"
  let params := ("mut array " ++ f.decl.array) :: f.decl.params.map ("word " ++ ·)
  let result := if f.decl.returnsWord then " returns word" else ""
  let visit := match f.visit with
    | none => ""
    | some v => s!" append only below {f.decl.params[v.index.val]}"
  s!"{f.decl.name}({String.intercalate ", " params}){result} steps at_most {f.code.bound.prettyAt sizeName} frames {1 + f.code.depth} {f.impl.effect f.decl.params sizeName}{visit}"

private def typeSummary (d : LinearType) : String :=
  if d.publicCases then
    let tags := d.cases.map fun (tag, payload) => s!"{tag}({payload})"
    s!"exits {d.name} = {String.intercalate " | " tags}"
  else
    let names := d.measures.map fun m => s!"  measure {m.name}"
    String.intercalate "\n" (s!"linear {d.name} (opaque)" :: names)

def Table.summaries (t : Table) : List String :=
  -- A contract without a progress clause exports receipt bounds only.
  let linkedProgress := Std.HashSet.ofList (t.owners.filterMap fun f =>
    if f.progress.isNone then some f.decl.name else none)
  let aliases := Std.HashSet.ofList (t.streams.filterMap fun f =>
    f.decl.contract.map fun _ => f.decl.name)
  let words := t.words.map fun (name, code) =>
    let params := String.intercalate ", " (code.params.map ("word " ++ ·))
    let bound := if code.variableCost then "at_most " else ""
    let post := (code.resultCap.map fun n => s!" ensures result <= {n}").getD ""
    let eq := (code.resultEq.map fun t => s!" ensures result == {t.render code.params}").getD ""
    s!"{name}({params}) returns word steps {bound}{code.cost}{post}{eq} inline"
  (t.types.filter fun d => !ModuleName.isPrivate d.name).map typeSummary ++ words ++
    (t.functions.filter fun f => !ModuleName.isPrivate f.decl.name).map Function.summary ++
    (t.streams.filter fun f => !ModuleName.isPrivate f.decl.name).map StreamFn.summary ++
    (t.owners.filter fun f => !ModuleName.isPrivate f.decl.name).map
      (·.summary t.types linkedProgress aliases)

end V.Borrow
