import V.WordExpr
import V.ArrayLoop

namespace V.Borrow

def wordIndex (f : ArrayFn) (name : String) : Except String (Fin f.params.length) :=
  let index := f.params.idxOf name
  if h : index < f.params.length then .ok ⟨index, h⟩
  else .error s!"unknown word '{name}'"

def wordLiteral (value : Nat) : Except String Word :=
  match Word.ofNat? value with
  | some word => .ok word
  | none => .error s!"word literal {value} exceeds 4294967295"

def checkArray (f : ArrayFn) (array : String) : Except String Unit :=
  unless array == f.array do
    throw s!"'{array}' is not the borrowed array '{f.array}'"

/-- Grouping private words under a state name does not make that name
    available for an item, search variable or checked address. -/
def checkBinder (f : ArrayFn) (kind name : String) : Except String Unit := do
  if name == f.array || f.inputs.contains name ||
      f.params.any (fun slot => slot == name || slot.startsWith (name ++ ".")) then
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

def param (f : ArrayFn) (name : String) :
    Except String (Vector Word f.params.length → Word) := do
  let idx ← wordIndex f name
  return fun args => args[idx]

end V.Borrow
