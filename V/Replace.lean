import V.Modules

/-!
# Resource conformance between libraries

Every old export must retain its kind, name, parameter types and return shape.
An implementation may reduce a price, result upper bound or output width.
A published exact word formula must hold for the replacement as well.
-/
namespace V.Modules

namespace Replacement

/-- Streams and loans both take a mutable target, then zero or more readers,
then words. The function kind is checked separately. -/
structure Signature where
  name : String
  readers : Nat
  words : Nat
  returnsWord : Bool
  deriving DecidableEq

def signatureLoan (f : Loan.Func) : Signature :=
  ⟨f.name, f.readers.length, f.params.length, f.returnsWord⟩

def signatureStream (f : Stream.Func) : Signature :=
  ⟨f.name, f.readers.length, f.params.length, f.returnsWord⟩

def wordFits (a b : Scalar.Helper) : Bool :=
  decide (a.name = b.name ∧ a.params.length = b.params.length ∧ a.cost ≤ b.cost ∧ a.upper ≤ b.upper)
    && a.preserves b

def ExactResult (a b : Scalar.Helper) : Prop :=
  ∀ xs t, b.result = some t → (a.run xs).1 = t.eval (Scalar.values xs)

theorem wordFits_sound {a b : Scalar.Helper} (h : wordFits a b = true) :
    a.name = b.name ∧ a.params.length = b.params.length ∧ a.cost ≤ b.cost ∧
      a.upper ≤ b.upper ∧ ExactResult a b := by
  simp only [wordFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨name, args, cost, bound⟩, ok⟩ := h
  exact ⟨name, args, cost, bound, Scalar.Helper.preserves_sound ok⟩

theorem exact_word {a b : Scalar.Helper} (h : wordFits a b = true) (args : List Scalar.Word)
    (published : b.result.isSome) : (a.run args).1 = (b.run args).1 := by
  obtain ⟨t, yes⟩ := Option.isSome_iff_exists.mp published
  exact ((wordFits_sound h).2.2.2.2 args t yes).trans (b.correct args t yes).symm

theorem word_run {a b : Scalar.Helper} (h : wordFits a b = true) (args : List Scalar.Word) :
    (a.run args).2 ≤ b.cost ∧ (a.run args).1.toNat ≤ b.upper := by
  obtain ⟨_, _, work, val, _⟩ := wordFits_sound h
  exact ⟨Nat.le_trans (a.paid args) work, Nat.le_trans (a.bounded args) val⟩

def loanFits (a b : Loan.Func) : Bool :=
  decide (signatureLoan a = signatureLoan b) && Loan.fits a b.quote.bill

theorem loanFits_sound {a b : Loan.Func} (h : loanFits a b = true) :
    signatureLoan a = signatureLoan b ∧ ∀ n, a.cost n ≤ b.cost n := by
  simp only [loanFits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, Loan.fits_sound h.2⟩

theorem loan_run {a b : Loan.Func} (h : loanFits a b = true) (buf readers args) :
    (a.execute buf readers args).2.Le (.tick (b.cost (Loan.limit buf readers))) :=
  (a.sound buf readers args).trans (Usage.tick_mono ((loanFits_sound h).2 _))

def formulaFits (a b : Stream.Formula) : Bool := a.bound.fits b.bound

theorem formulaFits_sound {a b : Stream.Formula} (h : formulaFits a b = true) (n : Nat) :
    a.eval n ≤ b.eval n := by
  simpa only [Stream.Formula.bound_eval] using Loan.Bound.fits_sound h n

def streamFits (a b : Stream.Func) : Bool :=
  decide (signatureStream a = signatureStream b) &&
    a.work.bill.fits b.work.bill &&
    a.output.bill.fits b.output.bill

theorem streamFits_sound {a b : Stream.Func} (h : streamFits a b = true) :
    signatureStream a = signatureStream b ∧ ∀ n, a.cost n ≤ b.cost n ∧ a.width n ≤ b.width n := by
  simp only [streamFits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, fun n => ⟨Loan.Bound.fits_sound h.1.2 n, Loan.Bound.fits_sound h.2 n⟩⟩

theorem stream_run {a b : Stream.Func} (h : streamFits a b = true)
    (rs : Stream.Readers) (args : List Scalar.Word) (n : Nat) (ok : ∀ xs ∈ rs, xs.length ≤ n) :
    (a.pass rs args).2.Le (.tick (b.cost n)) ∧ (a.run rs args).1.length ≤ b.width n := by
  obtain ⟨work, width⟩ := (streamFits_sound h).2 n
  exact ⟨(a.work_bounded rs args n ok).trans (Usage.tick_mono work),
    Nat.le_trans (a.bounded rs args n ok) width⟩

def covers {α : Type} (fits : α → α → Bool) (impl spec : List α) : Bool :=
  spec.all fun b => impl.any fun a => fits a b

theorem covers_sound {α : Type} {fits : α → α → Bool} {impl spec : List α}
    (h : covers fits impl spec = true) (b : α) (hb : b ∈ spec) :
    ∃ a ∈ impl, fits a b = true :=
  List.any_eq_true.mp (List.all_eq_true.mp h b hb)

def compatible (impl spec : Library) : Bool :=
  covers wordFits impl.words spec.words && covers loanFits impl.loans spec.loans &&
    covers streamFits impl.streams spec.streams

private def missing (lib : Library) (kind key : String) : String :=
  if lib.names.contains key then s!"'{key}' must remain a {kind}" else s!"missing {kind} '{key}'"

def reason (impl spec : Library) : String := Id.run do
  for b in spec.words do
    let some a := impl.words.find? (·.name == b.name) | return missing impl "word function" b.name
    if a.params.length != b.params.length then return s!"'{b.name}' changed arity"
    if a.cost > b.cost then return s!"'{b.name}' price {a.cost} exceeds {b.cost}"
    if a.upper > b.upper then return s!"'{b.name}' result bound {a.upper} exceeds {b.upper}"
    unless a.preserves b do return s!"'{b.name}' exact result unproved{b.exactText}"
  for b in spec.loans do
    let some a := impl.loans.find? (·.name == b.name) | return missing impl "loan" b.name
    if signatureLoan a != signatureLoan b then return s!"'{b.name}' changed loan signature"
    unless loanFits a b do return s!"'{b.name}' price unproved ({a.formula} <= {b.formula})"
  for b in spec.streams do
    let some a := impl.streams.find? (·.name == b.name) | return missing impl "stream" b.name
    if signatureStream a != signatureStream b then return s!"'{b.name}' changed stream signature"
    unless a.work.bill.fits b.work.bill do
      return s!"'{b.name}' pass price unproved ({a.formula} <= {b.formula})"
    unless a.output.bill.fits b.output.bill do
      return s!"'{b.name}' width unproved ({a.widthFormula} <= {b.widthFormula})"
  return "incompatible exports"

end Replacement

open Replacement

def against (new old : Library) : Except String String :=
  if compatible new old then
    .ok s!"checked signatures and upper bounds for {old.names.length} exports (exact words checked where specified, array data unchecked)"
  else .error (reason new old)

theorem against_sound {new old : Library} {msg : String} (h : against new old = .ok msg) :
    (∀ b ∈ old.words, ∃ a ∈ new.words, a.name = b.name ∧ a.params.length = b.params.length ∧
      a.cost ≤ b.cost ∧ a.upper ≤ b.upper ∧ ExactResult a b) ∧
    (∀ b ∈ old.loans, ∃ a ∈ new.loans, signatureLoan a = signatureLoan b ∧
      ∀ n, a.cost n ≤ b.cost n) ∧
    (∀ b ∈ old.streams, ∃ a ∈ new.streams, signatureStream a = signatureStream b ∧
      ∀ n, a.cost n ≤ b.cost n ∧ a.width n ≤ b.width n) := by
  unfold against at h
  split at h
  · rename_i ok
    simp only [compatible, Bool.and_eq_true] at ok
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha, yes⟩ := covers_sound ok.1.1 b hb
      exact ⟨a, ha, wordFits_sound yes⟩
    · intro b hb
      obtain ⟨a, ha, yes⟩ := covers_sound ok.1.2 b hb
      exact ⟨a, ha, loanFits_sound yes⟩
    · intro b hb
      obtain ⟨a, ha, yes⟩ := covers_sound ok.2 b hb
      exact ⟨a, ha, streamFits_sound yes⟩
  · contradiction

end V.Modules
