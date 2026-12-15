import V.WordExpr
import V.ArrayLoop

namespace V.Borrow

def wordSlot (names : List String) (name : String) : Except String (Fin names.length) :=
  let index := names.idxOf name
  if h : index < names.length then .ok ⟨index, h⟩
  else .error s!"unknown word '{name}'"

def wordIndex (f : ArrayFn) := wordSlot f.params

def wordLiteral (value : Nat) : Except String Word :=
  match Word.ofNat? value with
  | some word => .ok word
  | none => .error s!"word literal {value} exceeds 4294967295"

def checkArray (f : ArrayFn) (array : String) : Except String Unit :=
  unless array == f.array do
    throw s!"'{array}' is not the borrowed array '{f.array}'"

/-- Read the group before the first dot. The character-list operations
    here and in the binder check also reduce in kernel proofs of linking. -/
def wordRoot (name : String) : String :=
  String.ofList (name.toList.takeWhile (· != '.'))

/-- Grouping private words under a state name does not make that name
    available for an item, search variable or checked address. -/
def checkBinder (f : ArrayFn) (kind name : String) : Except String Unit := do
  let group := name.toList ++ ['.']
  if name == f.array || f.inputs.contains name ||
      f.params.any (fun slot => slot == name || group.isPrefixOf slot.toList) then
    throw s!"{kind} '{name}' shadows a parameter or local"

def loopWord (f : ArrayFn) (item name : String) :
    Except String (Digit f.params.length → Word) := do
  if name == item then
    return (·.word)
  let index ← wordIndex f name
  return fun digit => digit.args[index]

/-- Word expressions wrap after each operation. Values used as arguments
    are all evaluated in the caller before entering the child. -/
structure Formula (α : Type) where
  read : α → Word
  cost : Nat

private def frameContext {α : Type} (resolve : String → Except String (α → Word)) :
    ScalarContext (α → Word) (α → Word) where
  literal n := do
    let w ← wordLiteral n
    return fun _ => w
  variableRef := resolve
  length _ := .error "length requires a count expression"
  minimum x y env := min (x env) (y env)
  quotient x d := do
    let divisor ← wordLiteral d
    return fun env => Bin.div.evalWord (x env) divisor
  asWord := .ok
  binary op x y env := op.evalWord (x env) (y env)
  compare op x y env := op.evalWord (x env) (y env)
  select c x y env := Word.select (c env) (x env) (y env)
  invoke code args env := code.read (args.map (· env))

def formula (resolve : String → Except String (α → Word)) (e : Expr) :
    Except String (Formula α) := do
  return ⟨← e.scalar (frameContext resolve), e.cost⟩

def frameWord (names : List String) (name : String) :
    Except String (Vector Word names.length → Word) := do
  let idx ← wordSlot names name
  return fun args => args[idx]

def param (f : ArrayFn) := frameWord f.params

/-- Recognize the value of an already compiled formula. A proof annotation
    must never substitute a different evaluator or charge. -/
theorem formula_add_literal (f : ArrayFn) (name : String) (i : Fin f.params.length)
    (lookup : wordIndex f name = .ok i) (x : Nat) (w : Word) (lit : wordLiteral x = .ok w)
    (v : Formula (Vector Word f.params.length))
    (ok : formula (param f) (.bin .add (.var name) (.lit x)) = .ok v) :
    ∀ xs, v.read xs = Bin.add.evalWord xs[i] w := by
  unfold wordIndex at lookup
  simp [formula, param, frameWord, Expr.scalar, frameContext, lookup, lit, bind, Except.bind,
    Except.mapError, pure, Except.pure] at ok
  subst v
  exact fun _ => rfl

theorem formula_gt_literal (f : ArrayFn) (name : String) (i : Fin f.params.length)
    (lookup : wordIndex f name = .ok i) (x : Nat) (w : Word) (lit : wordLiteral x = .ok w)
    (v : Formula (Vector Word f.params.length))
    (ok : formula (param f) (.compare .gt (.var name) (.lit x)) = .ok v) :
    ∀ xs, v.read xs = Cmp.gt.evalWord xs[i] w := by
  unfold wordIndex at lookup
  simp [formula, param, frameWord, Expr.scalar, frameContext, lookup, lit, bind, Except.bind,
    pure, Except.pure] at ok
  subst v
  exact fun _ => rfl

theorem formula_var (f : ArrayFn) (name : String) (i : Fin f.params.length)
    (lookup : wordIndex f name = .ok i)
    (v : Formula (Vector Word f.params.length))
    (ok : formula (param f) (.var name) = .ok v) :
    ∀ xs, v.read xs = xs[i] := by
  unfold wordIndex at lookup
  simp [formula, param, frameWord, Expr.scalar, frameContext, lookup, bind, Except.bind,
    pure, Except.pure] at ok
  subst v
  exact fun _ => rfl

end V.Borrow
