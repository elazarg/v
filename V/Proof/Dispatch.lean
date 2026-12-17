import V.Next
import V.Refinement

/-! A strengthened law for a coroutine belongs to the same dispatch and
the same receipt as the published quote. -/
namespace V.Named

/-- Use the method lookup of a V caller on a self-contained library. -/
def embeddedMethod (source : String) (owner : Static.Kind) (method : Method) :
    Option (Next owner) := do
  let some p := embeddedLibrary source | none
  (nextContract p.types p.procs owner method).toOption

/-- Fund any provider certified for this law. The word arguments and
available cells in the law are the ones supplied to this dispatch. -/
theorem Next.dispatch_certified {owner : Static.Kind} (c : Next owner) {p : Procedure}
    (ok : c.signature.accepts p = true) {law : c.signature.Law}
    (cert : c.signature.certifies law p) (h : owner.denote) (ws : c.Words)
    (b : Budget) (paid : Within (c.budget h) b) :
    let f := c.signature.bind p ok
    let r := c.run f h ws b.cells
    c.dispatch f h ws b = some r ∧ c.Receipt h ws b.cells r ∧
      law (c.input h ws) b.cells r.1 := by
  obtain ⟨admitted, receipt⟩ := c.dispatch_sound (c.signature.bind p ok) h ws b paid
  exact ⟨admitted, receipt, (Signature.certifies_iff ok law).mp cert _ _⟩

namespace Next
variable {owner : Static.Kind} (c : Next owner) {field : String}
  (one : c.signature.results = [(field, owner)])

/-- Requote the current handle before every dispatch. Each turn gets a
fresh allowance. This fold does not draw on a single shared pool. -/
def dispatchAll (f : c.signature.Implementation) (h : owner.denote) (inputs : List c.Words) :
    Option owner.denote :=
  inputs.foldlM (fun state ws => do
    let r ← c.dispatch f state ws (c.budget state)
    pure (c.yielded one r.1)) h

/-- Induct over admitted turns using both the resource receipt and the
certified law. The result is the actual handle returned by the last call. -/
theorem dispatchAll_induct {p : Procedure} (ok : c.signature.accepts p = true)
    {law : c.signature.Law} (cert : c.signature.certifies law p)
    (inv : Nat → owner.denote → Prop)
    (step : ∀ i h ws r, inv i h → c.Receipt h ws (c.budget h).cells r →
      law (c.input h ws) (c.budget h).cells r.1 → inv (i + 1) (c.yielded one r.1))
    (h : owner.denote) (init : inv 0 h) (inputs : List c.Words) :
    ∃ last, c.dispatchAll one (c.signature.bind p ok) h inputs = some last ∧
      inv inputs.length last := by
  suffices ∀ i h, inv i h → ∃ last,
      c.dispatchAll one (c.signature.bind p ok) h inputs = some last ∧
      inv (i + inputs.length) last by
    simpa only [Nat.zero_add] using this 0 h init
  induction inputs with
  | nil => exact fun _ h ih => ⟨h, rfl, ih⟩
  | cons ws rest ih =>
    intro i state valid
    obtain ⟨yes, receipt, holds⟩ := c.dispatch_certified ok cert state ws _ (.refl _)
    obtain ⟨last, done, result⟩ := ih (i + 1) _ (step i state ws _ valid receipt holds)
    refine ⟨last, ?_, ?_⟩
    · rw [dispatchAll, List.foldlM_cons, yes]
      exact done
    · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using result

end Next
end V.Named
