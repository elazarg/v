import V.LinearElaboration
import V.LinearDeliveryFocus
import V.LinearLoan
import V.LinearStreamLoan
import V.LinearFixedStreamLoan
import V.LinearCommit
import V.LoanPrice

namespace V.Linear.Elaborated
open Code (Responsive Ready)

private def loanOperands (params : List String) (name : String) (args : List OwnArg)
    (arity : Nat) : Except String (Vector (Operand params.length) arity) := do
  arguments name arity (← args.mapM (Operand.compile params))

private def priceLoan (k : Nat) (name : String) (c : Cost) :=
  (loanPrice k c).mapError fun msg => s!"borrowing '{name}': {msg}"

/-- Symbolic flow carries a single debit expression. A linked capacity
    retry can use the length ceiling even when a private limit loses all
    precision at scope exit. The concrete gate retains both prices. -/
private def priceFixed (bound : Code.ExtentBound) (name : String) (p : Borrow.Tail j false r) (args : Vector (Operand k) j) :
    Except String {cost : Time k // ∀ n xs, p.quote n (args.map (Operand.read xs)) ≤ cost.eval n xs} := do
  let ⟨general, paid⟩ ← priceLoan k name p.bound
  match bound, h : p.wordBound with
  | .width, some candidate =>
    let other := candidate.val.pass args
    if other.linear.cap < general.linear.cap then
      return ⟨other, fun n xs => by
        simp only [other, Time.eval_pass, Borrow.Tail.quote]
        rw [h]
        exact Nat.min_le_right _ _⟩
  | _, _ => pure ()
  return ⟨general, fun n xs => Nat.le_trans (p.quote_le n _) (paid n xs)⟩

/-- A fixed edit can change every word while preserving the stock of
    the buffer. Its gate must be payable from the arguments alone. -/
private def fixedEstimate (p : Borrow.Tail j false r) (args : Vector (Operand k) j)
    (price : Time k) (sound : ∀ n xs, p.quote n (args.map (Operand.read xs)) ≤ price.eval n xs) :
    Option (Potential.Estimate (a := .array) (b := .array) (Code.borrowFixed p args price sound)) :=
  if h : price.linear.cap = 0 ∧ price.terms = [] then
    some ⟨(Form.const (1+j)).add price.linear, .const 0, by
      intro xs b space gate receipt run
      change Buffer at b
      cases allowed : gate (1 + j + p.quote b.data.size (args.map (Operand.read xs))) with
      | error msg =>
        rw [Code.borrowFixed_denied p args price sound xs b space gate allowed] at run
        contradiction
      | ok u =>
        cases u
        obtain ⟨other, ok, _, need, _, _, _, peak, len, cap, _⟩ :=
          Code.borrowFixed_receipt p args price sound xs b space gate allowed
        rw [run] at ok
        cases ok
        have paid := sound b.data.size xs
        have cost : price.eval b.data.size xs = price.linear.eval 0 xs := by
          simp [Time.eval, Form.eval, h.1, h.2, Terms.eval]
        rw [cost] at paid
        change Potential.Bound _ _ _ _ (1+b.capacity) (1+receipt.val.out.capacity) _ _ _
        simp only [Potential.Bound, Potential.stock, Form.eval_add, Form.eval_const,
          need, peak, len, cap]
        omega⟩
  else none

/-- Binding and discarding share the stream eligibility checks, the entry
    price, and the proof of a bounded refusal. -/
private def admittedStream {A : Type} [Owned.Footprint A] [Tagged A]
    (g : Borrow.StreamFn) (params : List String) (name : String) (args : List OwnArg)
    (deliver : Code.OnSuccess Code.streamInput g.decl.returnsWord A) :
    Except String {u : Code params.length Code.streamInput.El (A ⊕ (Code.streamInput.El ⊕ Empty))
      // u.Responsive} := do
  unless g.decl.inputs.length == 1 do
    throw s!"borrowing '{name}' requires one shared input, a fixed edit, or an unguarded two-reader cursor ending in commit"
  let words ← loanOperands params name args g.decl.params.length
  let checked : { cert // g.admission = some cert } ← match h : g.admission with
    | some cert => pure ⟨cert, h⟩
    | none => throw s!"borrowing '{name}' requires a single preallocation before edits"
  if form : g.markers = 0 ∧ (g.emits = [1] ∨ g.emits = [0]) then
    let ⟨price, sound⟩ ← priceLoan params.length name g.bound
    return ⟨_, Code.streamLoan_responsive g checked.val checked.property form.1 form.2
      words price sound deliver⟩
  throw s!"borrowing '{name}' requires at most one new word per input and no extra output"

private def fixedStream {g : Borrow.StreamFn} (c : Code.FixedStream.Checked g)
    (params : List String) (name : String) (args : List OwnArg) :
    let input := Code.FixedStream.input c.tail
    Except String {u : Code.WithResult params.length input input (Borrow.Result g.decl.returnsWord)
      // u.Responsive} := do
  let words ← loanOperands params name args g.decl.params.length
  let ⟨price, sound⟩ ← priceLoan params.length name g.bound
  return ⟨_, Code.FixedStream.responsive c words price sound⟩

/-- Array bodies are linked first. This one-way dependency lets a loan
    call a local helper without allowing a callback into an owned context. -/
def loan (arrays : Borrow.Table) (a : Port) (params : List String) (name : String)
    (args : List OwnArg) (bound : Code.ExtentBound) : Except String (Result params.length a) := do
  let operands := loanOperands params name args
  let priceFor := priceLoan params.length name
  if let some g := arrays.functions.find? (·.decl.name == name) then
    let ⟨eq⟩ ← expect a .array
    let words ← operands g.decl.params.length
    match g.impl with
    | .fixed p =>
      let ⟨price, sound⟩ ← priceFixed bound name p words
      return ⟨.array, eq.symm ▸ .proved (Responsive.borrowFixed p words price sound)
        (fixedEstimate p words price sound)⟩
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
  if let some c := Code.FixedStream.check g then
    let ⟨eq⟩ ← expect a (Code.FixedStream.input c.tail)
    let step ← fixedStream c params name args
    return ⟨Code.FixedStream.input c.tail, eq.symm ▸ .proved step.property.discard⟩
  let ⟨eq⟩ ← expect a Code.streamInput
  let step ← admittedStream g params name args .discard
  return ⟨loanResult, eq.symm ▸ .proved step.property⟩

/-- Validate the loan before checking any code that depends on the binding.
    An unconditional binding takes no fallback. The two-block spelling
    requires a checked fallback with the same output port as the success arm. -/
abbrev WordContinuation (k : Nat) (a : Port) (hasElse : Bool) :=
  (b : Port) → Elaborated (k+1) a b →
    (if hasElse then Elaborated k a b else Unit) → Elaborated k a b

/-- Both kinds of fallible loan restore the entire owner before the
    branch. Only the success branch extends the lexical word scope. -/
private def bindDelivery {k : Nat} (a input : Port) (path : List Bool) (name : String)
    (hasElse : Bool) (step : Code k input.El (Code.Delivery input.El (Borrow.Result true)))
    (total : step.Responsive) : Except String (WordContinuation k a hasElse) := do
  if enabled : hasElse = true then
    let ⟨_, ready⟩ ← Code.focusDelivery input step total path a
    return fun b yes fallback =>
      let no : Elaborated k a b := by simpa only [enabled, ↓reduceIte] using fallback
      ⟨_, _, (Ready.ofResponsive ready).seq (yes.ready.handleWord no.ready), none⟩
  else throw s!"'{name}' may grow, use 'then word' with an 'else' block to handle refusal"

def wordLoan (arrays : Borrow.Table) (a : Port) (params : List String)
    (path : List Bool) (name : String) (args : List OwnArg) (hasElse : Bool) (bound : Code.ExtentBound) :
    Except String (WordContinuation params.length a hasElse) := do
  let some g := arrays.functions.find? (·.decl.name == name) | do
    let some stream := arrays.streams.find? (·.decl.name == name)
      | throw s!"unknown array function '{name}'"
    if returns : stream.decl.returnsWord = true then
      if let some c := Code.FixedStream.check stream then
        let step ← fixedStream c params name args
        let ⟨_, ready⟩ ← Code.deliverFixedAt path a (Code.FixedStream.input c.tail)
          returns step.val step.property
        return fun _ yes _ => ⟨_, _, (Ready.ofResponsive ready).seq yes.ready.receive, none⟩
      let step ← admittedStream stream params name args (.keepWord returns)
      return ← bindDelivery a Code.streamInput path name hasElse step.val step.property
    throw s!"'{name}' is a stream helper that does not return a word"
  let helper : Borrow.Routine g.decl.params.length true ←
    if returns : g.decl.returnsWord = true then pure (returns ▸ g.impl)
    else throw s!"'{name}' does not return a word"
  let words ← loanOperands params name args g.decl.params.length
  match helper with
  | .fixed p =>
    let ⟨price, sound⟩ ← priceFixed bound name p words
    let ⟨_, ready⟩ ← Code.deliverFixed path a p words price sound
    return fun _ yes _ => ⟨_, _, (Ready.ofResponsive ready).seq yes.ready.receive, none⟩
  | .growing p =>
    let ⟨price, sound⟩ ← priceLoan params.length name p.bound
    bindDelivery a .array path name hasElse (Code.deliverWord p words price sound)
      (Code.deliverWord_responsive p words price sound)

end V.Linear.Elaborated
