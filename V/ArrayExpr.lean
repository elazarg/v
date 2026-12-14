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

private def compileWord {α : Type} (resolve : String → Except String (α → Word)) :
    Expr → Except String (α → Word)
  | .lit n => do
    let v ← wordLiteral n
    return fun _ => v
  | .var x => resolve x
  | .bin op a b => do
    let l ← compileWord resolve a
    let r ← compileWord resolve b
    return fun env => op.evalWord (l env) (r env)
  | .compare op a b => do
    let l ← compileWord resolve a
    let r ← compileWord resolve b
    return fun env => op.evalWord (l env) (r env)
  | .select condition yes no => do
    let c ← compileWord resolve condition
    let y ← compileWord resolve yes
    let n ← compileWord resolve no
    return fun env => Word.select (c env) (y env) (n env)
  | .min a b => do
    let l ← compileWord resolve a
    let r ← compileWord resolve b
    return fun env => min (l env) (r env)
  | .length .. => .error "length requires a count expression"

def formula (resolve : String → Except String (α → Word)) (e : Expr) :
    Except String (Formula α) := do
  return ⟨← compileWord resolve e, e.cost⟩

def param (f : ArrayFn) (name : String) :
    Except String (Vector Word f.params.length → Word) := do
  let idx ← wordIndex f name
  return fun args => args[idx]

end V.Borrow
