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

private def arithmetic (op : Bin) (x y : Word) : Word :=
  let v := match op with
    | .add => x.val + y.val
    | .sub => x.val + radix - y.val
    | .mul => x.val * y.val
    | .div => x.val / y.val
    | .mod => x.val % y.val
  ⟨v % radix, Nat.mod_lt _ (by decide)⟩

def formula (resolve : String → Except String (α → Word)) :
    Expr → Except String (Formula α)
  | .lit n => do
    let v ← wordLiteral n
    return ⟨fun _ => v, 1⟩
  | .var x => do return ⟨← resolve x, 1⟩
  | .bin op a b => do
    let l ← formula resolve a
    let r ← formula resolve b
    return ⟨fun env => arithmetic op (l.read env) (r.read env), l.cost + r.cost + 1⟩

  | .compare op a b => do
    let l ← formula resolve a
    let r ← formula resolve b
    return ⟨fun env => if op.test (l.read env).val (r.read env).val then ⟨1, by decide⟩ else ⟨0, by decide⟩,
      l.cost + r.cost + 1⟩
  | .select condition yes no => do
    let c ← formula resolve condition
    let y ← formula resolve yes
    let n ← formula resolve no
    return ⟨fun env =>
      let a := y.read env
      let b := n.read env
      if (c.read env).val != 0 then a else b,
      c.cost + y.cost + n.cost + 1⟩

def param (f : ArrayFn) (name : String) :
    Except String (Vector Word f.params.length → Word) := do
  let idx ← wordIndex f name
  return fun args => args[idx]

end V.Borrow
