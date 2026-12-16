import V.WordForward

namespace V.WordContract

/-- Specifications see the entry arguments. They have no access to private
    frame slots, mutable state or the provider's choice of imports. -/
def formula (params : List String) : Expr → Except String (WordTerm params.length)
  | .var name => return .arg (← Borrow.wordSlot params name)
  | .lit n => return .lit (← Borrow.wordLiteral n)
  | .bin op a b => return .bin op (← formula params a) (← formula params b)
  | .compare op a b => return .cmp op (← formula params a) (← formula params b)
  | .min a b => return .minimum (← formula params a) (← formula params b)
  | .select t a b => return .choose (← formula params t) (← formula params a) (← formula params b)
  | .length _ => .error "a result formula cannot read array lengths"
  | .invoke name .. => .error s!"a result formula cannot call '{name}', use only parameters and built-ins"

def declared (fn : WordFn) : Except String (Option (WordTerm fn.params.length)) :=
  fn.resultEq.mapM (formula fn.params)

/-- Diagnostics only. Probe endpoints and isolate coefficients. Failure
    to distinguish two formulas here never admits a declaration. -/
private def mismatch (names : List String) (asked actual : WordTerm names.length) : String := Id.run do
  let zero := Vector.replicate names.length (⟨0, by decide⟩ : Word)
  let one : Word := ⟨1, by decide⟩
  let maxWord : Word := ⟨4294967295, by decide⟩
  let probes := [zero, Vector.replicate names.length one, Vector.replicate names.length maxWord] ++
    ((List.finRange names.length).take 16).map (fun (i : Fin names.length) => zero.set i.val one i.isLt)
  for xs in probes do
    let expected := (asked.eval xs).val
    let got := (actual.eval xs).val
    if expected != got then
      let inputs := names.zipWith (fun name x => s!"{name}={x.val}") xs.toList
      return s!"at ({String.intercalate ", " inputs}) expected {expected}, got {got}"
  return s!"derived {actual.render names}"

def check (names : List String) (body : WordCore.Result names.length)
    (explain : Symbolic.Explain (fun xs => (body.code.run xs).val))
    (post : Option (WordTerm names.length)) :
    Except String (PLift (∀ t, post = some t → ∀ xs, (body.code.run xs).val = t.eval xs)) := do
  match hp : post with
  | none => return ⟨by simp [hp]⟩
  | some asked =>
    let proof ← explain.run' Symbolic.workLimit
    if let some same := proof.val.agrees asked then
      return ⟨by
        intro t eq xs
        rw [hp] at eq
        cases eq
        exact (proof.property xs).symm.trans (same.down xs)⟩
    else throw s!"cannot prove result == {asked.render names} ({mismatch names asked proof.val})"

end V.WordContract
