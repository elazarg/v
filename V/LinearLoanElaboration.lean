import V.LinearElaboration
import V.LinearDeliveryFocus
import V.LoanPrice

namespace V.Linear.Elaborated
open Code (Responsive Ready)

private def loanOperands (params : List String) (name : String) (args : List OwnArg)
    (arity : Nat) : Except String (Vector (Operand params.length) arity) := do
  arguments name arity (← args.mapM (Operand.compile params))

private def priceLoan (k : Nat) (name : String) (c : Cost) :=
  (loanPrice k c).mapError fun msg => s!"borrowing '{name}': {msg}"

/-- Symbolic flow carries a single debit expression. Prefer the estimate
    with less dependence on the array length. Concrete gates can use both. -/
private def priceFixed (name : String) (p : Borrow.Tail j false r) (args : Vector (Operand k) j) :
    Except String {cost : Time k // ∀ n xs, p.quote n (args.map (Operand.read xs)) ≤ cost.eval n xs} := do
  let ⟨general, paid⟩ ← priceLoan k name p.bound
  match h : p.wordBound with
  | none => pure ()
  | some candidate =>
    let other := candidate.val.pass args
    if other.linear.cap < general.linear.cap then
      return ⟨other, fun n xs => by
        simp only [other, Time.eval_pass, Borrow.Tail.quote]
        rw [h]
        exact Nat.min_le_right _ _⟩
  return ⟨general, fun n xs => Nat.le_trans (p.quote_le n _) (paid n xs)⟩

/-- Array bodies are linked first. This one-way dependency lets a loan
    call a local helper without allowing a callback into an owned context. -/
def loan (arrays : Borrow.Table) (a : Port) (params : List String) (name : String)
    (args : List OwnArg) : Except String (Result params.length a) := do
  let operands := loanOperands params name args
  let priceFor := priceLoan params.length name
  if let some g := arrays.functions.find? (·.decl.name == name) then
    let ⟨eq⟩ ← expect a .array
    let words ← operands g.decl.params.length
    match g.impl with
    | .fixed p =>
      let ⟨price, sound⟩ ← priceFixed name p words
      return ⟨.array, eq.symm ▸ .proved (Responsive.borrowFixed p words price sound)⟩
    | .growing p =>
      let ⟨price, sound⟩ ← priceFor p.bound
      return ⟨arrayLoanResult, eq.symm ▸ .proved (Responsive.borrowGrowing p words price sound)⟩
  let some g := arrays.streams.find? (·.decl.name == name)
    | throw s!"unknown array function '{name}'"
  if let some cert := g.commit then
    unless g.decl.inputs.length == 2 do throw s!"commit '{name}' requires two readers"
    let ⟨eq⟩ ← expect a reportInput
    let words ← operands g.decl.params.length
    let ⟨price, sound⟩ ← priceFor g.bound
    return ⟨commitResult, eq.symm ▸ .proved (Responsive.borrowCommit g cert words price sound)⟩
  if let some (.commit ..) := g.decl.body.getLast? then
    throw (s!"borrowing '{name}' requires an unguarded two-reader cursor ending in commit. " ++
      "An early return can skip the write. When the guard is public, test it in the owning caller before borrowing")
  unless g.decl.inputs.length == 1 do
    throw s!"borrowing '{name}' requires one shared input or an unguarded two-reader cursor ending in commit"
  let ⟨eq⟩ ← expect a (.pair .array .array)
  let words ← operands g.decl.params.length
  let checked : { cert // g.admission = some cert } ← match h : g.admission with
    | some cert => pure ⟨cert, h⟩
    | none => throw s!"borrowing '{name}' requires a single preallocation before edits"
  if form : g.markers = 0 ∧ g.emits = [1] then
    let ⟨price, sound⟩ ← priceFor g.bound
    let ok := Responsive.borrowStream g checked.val checked.property form.1 form.2 words price sound
    return ⟨loanResult, eq.symm ▸ .proved ok⟩
  throw s!"borrowing '{name}' requires at most one new word per input and no extra output"

/-- Validate the loan before checking any code that depends on the binding.
    An unconditional binding takes no fallback. The two-block spelling
    requires a checked fallback with the same output port as the success arm. -/
abbrev WordContinuation (k : Nat) (a : Port) (hasElse : Bool) :=
  (b : Port) → Elaborated (k+1) a b →
    (if hasElse then Elaborated k a b else Unit) → Elaborated k a b

def wordLoan (arrays : Borrow.Table) (a : Port) (params : List String)
    (path : List Bool) (name : String) (args : List OwnArg) (hasElse : Bool) :
    Except String (WordContinuation params.length a hasElse) := do
  let some g := arrays.functions.find? (·.decl.name == name) | do
    if arrays.streams.any (·.decl.name == name) then
      throw s!"'{name}' is a stream helper. Owning callers can bind words only from single-array helpers"
    throw s!"unknown array function '{name}'"
  let helper : Borrow.Routine g.decl.params.length true ←
    if returns : g.decl.returnsWord = true then pure (returns ▸ g.impl)
    else throw s!"'{name}' does not return a word"
  let words ← loanOperands params name args g.decl.params.length
  match helper with
  | .fixed p =>
    let ⟨price, sound⟩ ← priceFixed name p words
    let ⟨_, ready⟩ ← Code.deliverFixed path a p words price sound
    return fun _ yes _ => ⟨_, _, (Ready.ofResponsive ready).seq yes.ready.receive⟩
  | .growing p =>
    if enabled : hasElse = true then
      let ⟨price, sound⟩ ← priceLoan params.length name p.bound
      let ⟨_, ready⟩ ← Code.focusDelivery (Code.deliverWord p words price sound)
        (Code.deliverWord_responsive p words price sound) path a
      return fun b yes fallback =>
        let no : Elaborated params.length a b := by simpa only [enabled, ↓reduceIte] using fallback
        let handlers := yes.ready.receive.branch (no.ready.branch (.ofResponsive Responsive.absurd))
        ⟨_, _, (Ready.ofResponsive ready).seq (handlers.charge 0)⟩
    else throw s!"'{name}' may grow, use 'then word' with an 'else' block to handle refusal"

end V.Linear.Elaborated
