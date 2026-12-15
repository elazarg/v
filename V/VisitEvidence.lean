import V.VisitProgress
import V.VisitAmortization

namespace V.Borrow.Indexed

/-- Record the only frame slot an instruction can change. This information
    is independent of the chosen ranking word and erased from the path. -/
structure Instruction (k : Nat) (scope : Nat → Type) where
  action : Action k scope
  target : Option (Fin k)
  preserves : ∀ i, target ≠ some i → ∀ {n} (ctx : scope n) (s : State k n),
    (action.run ctx s).val.vars[i] = s.vars[i]

theorem untouched {k : Nat} (target i : Fin k) (vars : Vector Word k) (value : Word)
    (h : some target ≠ some i) : (vars.set target.val value target.isLt)[i] = vars[i] := by
  have ne : target.val ≠ i.val := fun eq => h (congrArg some (Fin.ext eq))
  simp [ne]

namespace Progress

variable {k : Nat} {cursor : Fin k} {stride : Nat} {m : List Domain}

def finish (body : Progress cursor stride []) (limit : Limit) (pos : 0 < stride)
    (range : body.needsRange = false) (room : body.needsRoom = false) : Scan k where
  cost := Path.amortizedCost body.path.cost limit stride body.idle body.last
  depth := body.path.depth
  run ctx := body.path.scan ctx limit
  paid ctx s := body.path.amortized_paid ctx limit s cursor stride body.idle body.last pos
    (body.valid range room ctx)

private def matchesSlot (f : ArrayFn) (name : String) (i : Fin f.params.length) :
    Option (PLift (wordIndex f name = .ok i)) :=
  match eq : wordIndex f name with
  | .ok j => if h : j = i then some ⟨by rw [h]⟩ else none
  | .error _ => none

/-- Evidence is about the compiled read function, not just a spelling. -/
private def rankRead (f : ArrayFn) (cursor : Fin f.params.length) (e : Expr)
    (v : Formula (Vector Word f.params.length)) (ok : formula (param f) e = .ok v) :
    Option (Σ offset : Nat, PLift (∀ vars, (v.read vars).val = (vars[cursor].val + offset) % radix)) :=
  match e with
  | .var name =>
    if let some ⟨h⟩ := matchesSlot f name cursor then
      some ⟨0, ⟨by
        intro vars
        rw [formula_var f name cursor h v ok, Nat.add_zero, Nat.mod_eq_of_lt vars[cursor].isLt]⟩⟩
    else none
  | .bin .add (.var name) (.lit x) =>
    if let some ⟨h⟩ := matchesSlot f name cursor then
      if fits : x < radix then
        have lit : wordLiteral x = .ok ⟨x, fits⟩ := by simp [wordLiteral, Word.ofNat?, fits]
        some ⟨x, ⟨by
          intro vars
          rw [formula_add_literal f name cursor h x _ lit v ok]
          rfl⟩⟩
      else none
    else none
  | _ => none

private def fixed (v : Formula α) (vars : α) : Timed Word v.cost :=
  .full (v.read vars) v.cost

def test (f : ArrayFn) (cursor : Fin f.params.length) (stride : Nat) (e : Expr)
    (v : Formula (Vector Word f.params.length)) (ok : formula (param f) e = .ok v) :
    Progress cursor stride m → Progress cursor stride m → Progress cursor stride m :=
  match e with
  | .compare .gt (.var name) (.lit x) =>
    if let some ⟨h⟩ := matchesSlot f name cursor then
      if fits : x + stride < radix then
        have hx : x < radix := by omega
        have lit : wordLiteral x = .ok ⟨x, hx⟩ := by simp [wordLiteral, Word.ofNat?, hx]
        fun yes no => branch (fixed v) yes no (some ⟨by
          intro vars zero
          change (v.read vars).val = 0 at zero
          rw [formula_gt_literal f name cursor h x _ lit v ok] at zero
          by_cases gt : vars[cursor].val > x
          · simp [Cmp.evalWord, Cmp.test] at zero
            split at zero <;> first | contradiction | omega
          omega⟩)
      else fun yes no => branch (fixed v) yes no
    else fun yes no => branch (fixed v) yes no
  | _ => fun yes no => branch (fixed v) yes no

def checked (f : ArrayFn) (cursor : Fin f.params.length) (stride : Nat) (d : Domain)
    (e : Expr) (v : Formula (Vector Word f.params.length)) (ok : formula (param f) e = .ok v) :
    Progress cursor stride (d :: m) → Progress cursor stride m → Progress cursor stride m :=
  let candidate : Probe bounded f.params.length d :=
    ⟨v.cost, fun {n} inputs vars => (fixed v vars).map (probeWord (d.length n inputs))⟩
  match rankRead f cursor e v ok with
  | some ⟨offset, read⟩ =>
    if exactSlot : offset + 1 = stride then
      fun yes no => probe candidate yes no (some ⟨by
        intro n inputs vars hit fits
        have present : (v.read vars).val < d.length n inputs := by
          by_cases absent : (v.read vars).val < d.length n inputs
          · exact absent
          simp [candidate, fixed, Timed.full, Timed.map, probeWord, absent] at hit
          contradiction
        rw [read.down, Nat.mod_eq_of_lt (by omega)] at present
        have := d.length_le n inputs
        omega⟩)
    else fun yes no => probe candidate yes no
  | none => fun yes no => probe candidate yes no

def update (f : ArrayFn) (cursor : Fin f.params.length) (stride : Nat)
    (e : Expr) (v : Formula (Vector Word f.params.length)) (ok : formula (param f) e = .ok v)
    (rest : Progress cursor stride m) : Except String (Progress cursor stride m) := do
  let act := Action.assign (scope := Scope bounded m) cursor (fixed v)
  if adv : rest.advances = false then
    if last : rest.idle = 0 then return step act rest (.inr ⟨last, adv⟩)
    if let some ⟨inc, read⟩ := rankRead f cursor e v ok then
      if h : inc = stride then
        return increment act rest adv (by
          intro n ctx s
          simp [act, Action.assign, fixed, Timed.full, Timed.map, Timed.add, read.down, h])
  throw s!"amortize needs a single cursor increment by {stride} on a continuing path"

end Progress
end V.Borrow.Indexed
